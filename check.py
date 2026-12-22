"""From-scratch checker for PROOF.md (agW).  Run:  python check.py   (ortools lives in user site-packages, so no -I)
Everything here is exact integer arithmetic except the clearly labelled
"evidence" printouts.  Uses ortools CP-SAT (2 workers) for exact alpha.

Checks
 (1) Lemma 1 on instances: polarity graphs ER_q (q = 3, 5, 7) are C4-free with
     pairwise edge-disjoint triangles; deleting one random edge per triangle
     gives a graph of girth >= 5; its alpha is compared with the exact
     first-moment threshold s* of Lemma 1.
 (2) The arithmetic of Lemma 1: for a grid of (n, a), the explicit
     s0 = a + ceil(2a*log_3(e n)) (computed with a safe integer upper bound
     for log_3(e n)) satisfies the exact inequality C(n,s0)^(2a) * 3^(a s0)
     < 3^(s0^2), i.e. E[#independent s0-sets] < 1.
 (3) Theorems 2 and 2' on instances: every step of the proof (k-core, second
     neighbourhoods, pentagon injection, Turan bound, per-vertex pentagon
     counts) on girth-5 graphs.
"""
import itertools, math, random, sys
from math import comb
from ortools.sat.python import cp_model


def er_graph(q):
    pts = []
    for x in range(q):
        for y in range(q):
            pts.append((x, y, 1))
    for x in range(q):
        pts.append((x, 1, 0))
    pts.append((1, 0, 0))
    n = len(pts)
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            a, b = pts[i], pts[j]
            if (a[0] * b[0] + a[1] * b[1] + a[2] * b[2]) % q == 0:
                adj[i].add(j); adj[j].add(i)
    return adj


def hoffman_singleton():
    idx = {}
    for h in range(5):
        for i in range(5):
            idx[('P', h, i)] = len(idx)
    for j in range(5):
        for i in range(5):
            idx[('Q', j, i)] = len(idx)
    adj = [set() for _ in range(50)]
    def e(u, v):
        adj[idx[u]].add(idx[v]); adj[idx[v]].add(idx[u])
    for h in range(5):
        for i in range(5):
            e(('P', h, i), ('P', h, (i + 1) % 5))
            e(('Q', h, i), ('Q', h, (i + 2) % 5))
            for j in range(5):
                e(('P', h, i), ('Q', j, (h * j + i) % 5))
    return adj


def c4_free(adj):
    n = len(adj)
    for i in range(n):
        for j in range(i + 1, n):
            if len(adj[i] & adj[j]) >= 2:
                return False
    return True


def triangles(adj):
    n = len(adj)
    T = []
    for i in range(n):
        for j in adj[i]:
            if j > i:
                for k in adj[i] & adj[j]:
                    if k > j:
                        T.append((i, j, k))
    return T


def alpha_exact(adj, timelimit=300):
    n = len(adj)
    m = cp_model.CpModel()
    x = [m.NewBoolVar(f"x{i}") for i in range(n)]
    for i in range(n):
        for j in adj[i]:
            if j > i:
                m.AddBoolOr([x[i].Not(), x[j].Not()])
    m.Maximize(sum(x))
    s = cp_model.CpSolver()
    s.parameters.num_workers = 2
    s.parameters.max_time_in_seconds = timelimit
    st = s.Solve(m)
    if st != cp_model.OPTIMAL:
        raise RuntimeError("alpha not proved optimal")
    I = [i for i in range(n) if s.Value(x[i])]
    for a in I:  # re-verify independence
        for b in I:
            assert b not in adj[a]
    return len(I)


def first_moment_threshold(n, a):
    """least s with C(n,s)^(2a) * 3^(a s) < 3^(s^2)  (exact integers)."""
    for s in range(1, n + 1):
        if comb(n, s) ** (2 * a) * 3 ** (a * s) < 3 ** (s * s):
            return s
    return n + 1


def five_cycles(adj):
    """number of 5-cycles in a graph of girth >= 5 (count closed 3-paths)."""
    n = len(adj)
    cnt = 0
    for u in range(n):
        for x in adj[u]:
            for y in adj[x]:
                if y == u:
                    continue
                for w in adj[y]:
                    if w == x or w == u:
                        continue
                    c = adj[u] & adj[w]
                    c.discard(x); c.discard(y)
                    cnt += len(c)
    assert cnt % 10 == 0
    return cnt // 10


def pentagons_per_vertex(adj):
    """number of 5-cycles through each vertex (girth >= 5)."""
    n = len(adj)
    cnt = [0] * n
    for u in range(n):
        for x in adj[u]:
            for y in adj[x]:
                if y == u:
                    continue
                for w in adj[y]:
                    if w == x or w == u:
                        continue
                    c = adj[u] & adj[w]
                    c.discard(x); c.discard(y)
                    cnt[u] += len(c)
    assert all(c % 2 == 0 for c in cnt)
    return [c // 2 for c in cnt]


def kcore(adj, k):
    alive = set(range(len(adj)))
    changed = True
    while changed:
        changed = False
        for v in list(alive):
            if len(adj[v] & alive) < k:
                alive.discard(v); changed = True
    return alive


def check_theorem2(adj, a, name):
    n = len(adj)
    P = five_cycles(adj)
    print(f"  [{name}] n={n} alpha={a} pentagons P={P}")
    pv = pentagons_per_vertex(adj)
    assert sum(pv) == 5 * P
    k = 2
    ok = True
    while k * (k - 1) <= n:
        if k * (k - 1) >= 2 * a:
            H = kcore(adj, k)
            m = len(H)
            # Theorem 2': B = vertices on fewer than k^2(k-1)^2/(4 alpha) pentagons; |B| <= k alpha
            B = [v for v in range(n) if 4 * a * pv[v] < (k * (k - 1)) ** 2]
            assert not (set(B) & H)
            good2 = len(B) <= k * a
            ok &= good2
            print(f"    k={k}: |B|={len(B)} <= k*alpha={k*a}: {good2}")
            if 2 * (n - m) >= n:            # case 1: |R| >= n/2
                # R is (k-1)-degenerate -> alpha >= |R|/k >= n/(2k)
                good = (2 * k * a >= n)
                ok &= good
                print(f"    k={k}: core size {m}, case 1, 2k*alpha >= n: {good}")
            else:
                tot = 0
                for v in H:
                    Nv = adj[v] & H
                    S = set()
                    for u in Nv:
                        B = (adj[u] & H) - {v}
                        assert not (B & S) and not (B & Nv) and v not in B
                        S |= B
                    assert len(S) >= k * (k - 1)
                    eS = sum(len(adj[x] & S) for x in S) // 2
                    # Turan bound used in the proof: 4*alpha*e(S_v) >= k^2(k-1)^2
                    assert 4 * a * eS >= (k * (k - 1)) ** 2, (v, eS)
                    tot += eS
                assert 5 * P >= tot
                good = 40 * a * P > n * (k * (k - 1)) ** 2
                ok &= good
                print(f"    k={k}: core size {m}, case 2, 5P={5*P} >= sum e(S_v)={tot}; 40aP > n k^2(k-1)^2: {good}")
        k += 1
    return ok


def main():
    random.seed(20261222)
    allok = True
    print("(1) Lemma 1 on polarity graphs ER_q")
    girth5 = []
    for q in (3, 5, 7):  # q=11: CP-SAT did not prove alpha optimal in 300 s
        adj = er_graph(q)
        n = len(adj)
        assert c4_free(adj)
        T = triangles(adj)
        edges_in_T = [frozenset(p) for t in T for p in itertools.combinations(t, 2)]
        assert len(edges_in_T) == len(set(edges_in_T)), "triangles not edge-disjoint"
        a = alpha_exact(adj)
        sstar = first_moment_threshold(n, a)
        print(f" q={q}: n={n}, e={sum(map(len, adj))//2}, triangles={len(T)}, alpha(ER_q)={a}, s*={sstar}")
        for trial in range(3):
            adj2 = [set(s) for s in adj]
            for t in T:
                u, v = random.choice(list(itertools.combinations(t, 2)))
                adj2[u].discard(v); adj2[v].discard(u)
            assert c4_free(adj2) and not triangles(adj2)
            a2 = alpha_exact(adj2)
            good = a2 <= sstar - 1
            allok &= good and a2 >= a
            print(f"   trial {trial}: girth>=5 ok, alpha(G-D)={a2}  (alpha(G)={a} <= this <= s*-1={sstar-1}: {good})")
            if trial == 0:
                girth5.append((f"ER_{q}-D", adj2, a2))

    print("(2) arithmetic of Lemma 1 (exact integers)")
    # integer L(n) >= log_3(e n): smallest L with 3^L >= 3 n  (since e < 3)
    for n in (10, 57, 133, 500, 1000, 2000):
        L = 0
        while 3 ** L < 3 * n:
            L += 1
        for a in sorted(set([1, 2, 3, 5, 8, int(math.isqrt(n)), n // 10 or 1, n // 3 or 1])):
            s0 = a + 2 * a * L
            if s0 > n:
                continue  # then alpha <= n < s0 trivially
            good = comb(n, s0) ** (2 * a) * 3 ** (a * s0) < 3 ** (s0 * s0)
            allok &= good
            if not good:
                print("   FAIL", n, a, s0)
        print(f"   n={n}: inequality holds on the grid")

    print("(3) Theorem 2 on girth-5 graphs")
    hs = hoffman_singleton()
    assert all(len(s) == 7 for s in hs) and c4_free(hs) and not triangles(hs)
    girth5.append(("Hoffman-Singleton", hs, alpha_exact(hs)))
    for name, adj2, a2 in girth5:
        allok &= check_theorem2(adj2, a2, name)
    print("ALL CHECKS PASSED" if allok else "SOME CHECK FAILED")


if __name__ == "__main__":
    main()
