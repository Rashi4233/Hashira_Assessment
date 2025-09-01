import java.io.*;

import java.math.BigInteger;

import java.nio.charset.StandardCharsets;

import java.util.*;

import java.util.regex.Matcher;

import java.util.regex.Pattern;



public class Main {



    // ---------- Exact rational number with BigInteger ----------

    static final class BigRational {

        final BigInteger num; // numerator

        final BigInteger den; // denominator > 0



        BigRational(BigInteger n, BigInteger d) {

            if (d.signum() == 0) throw new ArithmeticException("Zero denominator");

            if (d.signum() < 0) { n = n.negate(); d = d.negate(); }

            BigInteger g = n.gcd(d);

            this.num = n.divide(g);

            this.den = d.divide(g);

        }



        static BigRational of(BigInteger n) { return new BigRational(n, BigInteger.ONE); }



        BigRational add(BigRational other) {

            // (a/b) + (c/d)

            BigInteger a = this.num, b = this.den, c = other.num, d = other.den;

            BigInteger gcd1 = a.gcd(d);

            BigInteger gcd2 = c.gcd(b);

            a = a.divide(gcd1); d = d.divide(gcd1);

            c = c.divide(gcd2); b = b.divide(gcd2);

            BigInteger numerator = a.multiply(d).add(c.multiply(b));

            BigInteger denominator = b.multiply(d);

            return new BigRational(numerator, denominator);

        }



        BigRational mul(BigRational other) {

            // (a/b)*(c/d) with cross-cancellation

            BigInteger a = this.num, b = this.den, c = other.num, d = other.den;

            BigInteger gcd1 = a.gcd(d);

            BigInteger gcd2 = c.gcd(b);

            a = a.divide(gcd1); d = d.divide(gcd1);

            c = c.divide(gcd2); b = b.divide(gcd2);

            return new BigRational(a.multiply(c), b.multiply(d));

        }



        BigInteger toIntegerExact() {

            if (!den.equals(BigInteger.ONE)) {

                if (!num.mod(den).equals(BigInteger.ZERO)) {

                    throw new ArithmeticException("Non-integer rational: " + num + "/" + den);

                }

            }

            return num.divide(den);

        }



        @Override

        public String toString() {

            if (den.equals(BigInteger.ONE)) return num.toString();

            return num + "/" + den;

        }

    }



    // ---------- Point (x, y) ----------

    static final class Point {

        final BigInteger x;

        final BigInteger y;

        Point(BigInteger x, BigInteger y) { this.x = x; this.y = y; }

    }



    public static void main(String[] args) throws Exception {

        String json = readAll(System.in);



        // parse n and k

        int n = extractInt(json, "\"n\"\\s*:\\s*(\\d+)");

        int k = extractInt(json, "\"k\"\\s*:\\s*(\\d+)");



        List<Point> points = parseShares(json);

        if (points.size() < k) {

            System.err.println("Not enough shares provided: found " + points.size() + ", need " + k);

            System.exit(1);

        }



        // deterministic order

        points.sort(Comparator.comparing(p -> p.x));



        BigInteger constant = recoverConstantMajority(points, k);

        System.out.println(constant.toString());

    }



    // Read all stdin

    private static String readAll(InputStream in) throws IOException {

        ByteArrayOutputStream bos = new ByteArrayOutputStream();

        byte[] buf = new byte[8192];

        int r;

        while ((r = in.read(buf)) != -1) bos.write(buf, 0, r);

        return bos.toString(StandardCharsets.UTF_8);

    }



    private static int extractInt(String text, String regex) {

        Matcher m = Pattern.compile(regex).matcher(text);

        if (!m.find()) throw new IllegalArgumentException("Missing key for regex: " + regex);

        return Integer.parseInt(m.group(1));

    }



    // Parse entries with numeric keys: "1": { "base": "10", "value": "4" }, ...

    private static List<Point> parseShares(String json) {

        List<Point> pts = new ArrayList<>();

        Pattern entryPat = Pattern.compile("\"(\\d+)\"\\s*:\\s*\\{([^}]*)\\}", Pattern.DOTALL);

        Matcher m = entryPat.matcher(json);

        while (m.find()) {

            String key = m.group(1);

            String inner = m.group(2);

            String baseStr = findQuoted(inner, "\"base\"\\s*:\\s*\"([^\"]+)\"");

            String valueStr = findQuoted(inner, "\"value\"\\s*:\\s*\"([^\"]+)\"");

            if (baseStr == null || valueStr == null) continue;

            int base = Integer.parseInt(baseStr.trim());

            BigInteger valueBI = fromBase(valueStr.trim().toLowerCase(), base);

            BigInteger x = new BigInteger(key); // use index as x-coordinate

            pts.add(new Point(x, valueBI));

        }

        return pts;

    }



    private static String findQuoted(String text, String regex) {

        Matcher m = Pattern.compile(regex).matcher(text);

        return m.find() ? m.group(1) : null;

    }



    // Convert a value string in base 'base' to BigInteger (supports up to base 36)

    private static BigInteger fromBase(String s, int base) {

        if (s.isEmpty()) return BigInteger.ZERO;

        BigInteger b = BigInteger.valueOf(base);

        BigInteger acc = BigInteger.ZERO;

        for (int i = 0; i < s.length(); ++i) {

            char ch = s.charAt(i);

            int digit = Character.digit(ch, base);

            if (digit < 0) throw new IllegalArgumentException("Invalid digit '" + ch + "' for base " + base);

            acc = acc.multiply(b).add(BigInteger.valueOf(digit));

        }

        return acc;

    }



    // Lagrange interpolation evaluated at x = 0 for exactly k points

    private static BigRational lagrangeAtZero(List<Point> comb) {

        int k = comb.size();

        BigRational total = new BigRational(BigInteger.ZERO, BigInteger.ONE);

        for (int i = 0; i < k; ++i) {

            Point pi = comb.get(i);

            BigRational term = BigRational.of(pi.y);

            for (int j = 0; j < k; ++j) {

                if (j == i) continue;

                Point pj = comb.get(j);

                BigInteger numer = pj.x.negate();            // -x_j

                BigInteger denom = pi.x.subtract(pj.x);      // x_i - x_j

                term = term.mul(new BigRational(numer, denom));

            }

            total = total.add(term);

        }

        return total;

    }



    // If n==k compute once. If n>k compute for all combinations and pick majority result.

    private static BigInteger recoverConstantMajority(List<Point> pts, int k) {

        int n = pts.size();

        Map<String, Integer> freq = new HashMap<>();

        Map<String, BigInteger> strToBI = new HashMap<>();



        List<int[]> combos = new ArrayList<>();

        combineIndices(n, k, 0, new int[k], combos);



        for (int[] idxs : combos) {

            List<Point> comb = new ArrayList<>(k);

            for (int id : idxs) comb.add(pts.get(id));

            try {

                BigRational r = lagrangeAtZero(comb);

                BigInteger val = r.toIntegerExact(); // expect integer result

                String key = val.toString();

                freq.put(key, freq.getOrDefault(key, 0) + 1);

                strToBI.put(key, val);

            } catch (ArithmeticException ex) {

                // skip invalid combinations (shouldn't happen for valid input)

            }

        }



        if (freq.isEmpty()) throw new IllegalStateException("No valid interpolation result found.");



        String best = null;

        int bestCount = -1;

        for (Map.Entry<String,Integer> e : freq.entrySet()) {

            if (e.getValue() > bestCount) { bestCount = e.getValue(); best = e.getKey(); }

        }

        return strToBI.get(best);

    }



    // Generate combinations [0..n-1] choose k

    private static void combineIndices(int n, int k, int start, int[] cur, List<int[]> out) {

        if (k == 0) { out.add(cur.clone()); return; }

        for (int i = start; i <= n - k; ++i) {

            cur[cur.length - k] = i;

            combineIndices(n, k - 1, i + 1, cur, out);

        }

    }

}