# Graphs of girth five and Erdős problem 159

**Erdős problem 159 itself stays open.** Nothing here proves or disproves it.
What is proved:

1. The girth-5 form (H) is equivalent to problem 159. The proof is checked in
   Lean.
2. Problem 159 implies an open weak form of a conjecture on polarity graphs.
3. Elementary pentagon-counting theorems describe what a counterexample must
   look like.

## 1. Statements

**Problem 159** (erdosproblems.com/159, $100). Is there a c > 0 with
R(C4, K_t) = O(t^(2-c))?

**(H4)**, the independence form of 159: there are eps > 0 and N such that
every graph G on n >= N vertices without a 4-cycle has an independent set of
size at least n^(1/2+eps).

**(H)**, the girth-5 form: the same as (H4), but only for graphs with no
triangle and no 4-cycle.

**Ramsey forms.** (H4) is equivalent to the Ramsey form of 159 by the usual
translation, and (H) is equivalent to r({C3,C4},K_t) = O(t^(2-c')). The
translation goes as follows:

* If r = R(C4,K_t) and G has r-1 vertices with alpha < t, then (H4) gives
  t > (r-1)^(1/2+eps).
* Conversely, if alpha(G) = a, then n < R(C4, K_{a+1}) <= C(a+1)^(2-c), so
  a >= (n/C)^(1/(2-c)) - 1, which is at least n^(1/2+eps) for large n whenever
  1/2 + eps < 1/(2-c).

## 2. What was known

* Bounds: c t^(3/2)/(log t)^(3/2) <= R(C4,K_t) <= C t^2/(log t)^2. The lower
  bound is Spencer's (1977); the upper bound is due to Szemerédi (unpublished,
  cited by Erdős, Faudree, Rousseau and Schelp) and was published by Caro, Li,
  Rousseau and Zhang.
* No polynomial improvement in either direction is known. The introduction
  of Campos, Jenssen, Michelen, Pfender and Sahasrabudhe (arXiv 2511.10641,
  November 2025, section 1.1) still lists 159 as a conjecture. It notes that for even cycles no construction beats the random deletion
  threshold by a polynomial factor.
* Every n-vertex C4-free graph has alpha >= c sqrt(n) log n. The mechanism:
  each neighbourhood induces a matching, and locally sparse graphs satisfy
  the Ajtai–Komlós–Szemerédi bound.
* Graphs with no C3, C4 or C5 have alpha >= c n^(2/3). This is classical:
  the second neighbourhoods are independent.
* Tait and Timmons, "Independent sets in polarity graphs" (arXiv 1601.05058),
  Conjecture 1.2: every polarity graph of a projective plane of order q has
  alpha = Ω(q^(3/2)).
  - It is proved for special families: orthogonal polarities of PG(2,q)
    (Mubayi–Williford), unitary polarities, and some planar-polynomial planes.
  - We found no bound of the form q^(1+eps) for arbitrary planes.

## 3. Lemma 1: one edge per triangle

**Lemma 1.** Let G be a C4-free graph on n vertices. Let a be an integer such
that every independent set of G has at most a vertices. Let s be an integer
with

    C(n,s)^(2a) * 3^(a s) < 3^(s^2).

Choose one vertex f(t) in every triangle t of G, and delete the edge of t
opposite to f(t). For at least one such choice, the resulting graph G_f:

* has no triangle;
* has no 4-cycle;
* has no independent set of size s.

The condition on s holds, for example, for s = a(1 + 2L) whenever 3^L > n.

*Proof.*

1. **Triangles are edge-disjoint.** Two triangles xyz and xyw sharing the
   edge xy would give the 4-cycle x z y w.
2. **Structure of G_f.** G_f is a subgraph of G, so it has no 4-cycle. Every
   triangle of G lost an edge, so G_f has no triangle.
3. **The key constraint.** Fix an s-set I and a choice f for which I is
   independent in G_f. Let t be a triangle with |t ∩ I| >= 2. Then f(t) ∉ I.
   Indeed, suppose x = f(t) ∈ I, and take y ∈ t ∩ I with y ≠ x. The edge xy
   must have been deleted. The only triangle containing x and y is t, and t
   lost the edge opposite x, which does not contain x. Contradiction.
4. **Counting choices.** There are 3^|T| choices in total, where T is the
   set of triangles. Let K(I) be the set of triangles meeting I in at least
   two vertices. On each such triangle, f is restricted to the at most one
   vertex of t outside I. So at most 3^(|T| - |K(I)|) choices make I
   independent.
5. **K(I) versus edges of G[I].** If some choice makes I independent, then
   by step 3 every triangle in K(I) meets I in exactly two vertices. Every
   edge of G[I] lies in a triangle of K(I), and different edges lie in
   different triangles. Hence e(G[I]) <= |K(I)|.
6. **Turán bound.** By Turán's theorem in Caro–Wei form,
   s^2 <= a(s + 2 e(G[I])) <= a s + 2a|K(I)|. With the hypothesis this gives
   C(n,s)^(2a) < 3^(2a|K(I)|), that is, C(n,s) < 3^|K(I)|.
7. **Union bound.** Summing over the C(n,s) sets I, fewer than 3^|T| choices
   make some s-set independent. So some choice f makes none independent. ∎

**Theorem 1.** (H) ⇔ (H4). Equivalently,

    r({C3,C4},K_t) <= R(C4,K_t) <= r({C3,C4}, K_{O(t log t)}).

*Proof.*

1. **(H4) ⇒ (H).** Trivial: every graph without C3 and C4 is C4-free.
2. **Setup for (H) ⇒ (H4).** Let G be C4-free with independence number a.
   Take L = floor(log_3 n) + 1 and s = a(1 + 2L).
3. **Apply Lemma 1.** It gives a graph without C3 and C4 on the same n
   vertices whose independent sets all have fewer than s vertices.
4. **Apply (H).** (H) gives n^(1/2+eps) < s = a(1 + 2L). Since
   1 + 2L <= n^(eps/2) for large n, we get a > n^(1/2+eps/2). ∎

In the Ramsey display, n < R(C4,K_t) = O(t^2), so L = O(log t).

**Lean.** The file `E159.lean` proves Lemma 1 in exactly this finite form
(`E159.lemma1`, `E159.lemma1_indepNum`) and Theorem 1 (`E159.H_iff_H4`):

* Setting: finite simple graphs in Mathlib.
* "No 4-cycle" is `(cycleGraph 4).Free G`; "no triangle" is
  `G.CliqueFree 3`.
* Independence uses `IsIndepSet` (and `indepNum` in `lemma1_indepNum`).
* It contains no `sorry`. `#print axioms` lists only propext,
  Classical.choice and Quot.sound.
* Turán's bound is proved inside the file (Caro–Wei by induction, then
  Sedrakyan's inequality).

**Corollary 2.** (H) implies alpha >= q^(1+eps') for the polarity graph of
every projective plane of order q with a polarity, for q large.

*Proof.* Two distinct polar lines meet in one point, so a polarity graph is
C4-free on q^2+q+1 vertices. Apply (H4), which follows from (H) by
Theorem 1. ∎

This is a weak form of the Tait–Timmons conjecture for all planes. It is
open as far as we found.

**Novelty.** We searched for the reduction (random or counted deletion of one
edge per triangle) and found nothing. The argument is elementary and may be
folklore.

## 4. Pentagons in a counterexample

In this section F has girth at least 5, n vertices, alpha = alpha(F), and P
five-cycles. Let k >= 2 be an integer with k(k-1) >= 2 alpha.

**Theorem 2'.** Let B be the set of vertices lying on fewer than
k^2(k-1)^2/(4 alpha) five-cycles. Then alpha >= |B|/k.

*Proof.*

1. **k-core.** Let H be the k-core of F: delete vertices of degree < k
   repeatedly. Let R be the set of deleted vertices.
2. **R is k-colourable.** F[R] is (k-1)-degenerate, so alpha >= |R|/k.
3. **Second neighbourhood of a core vertex.** Let v ∈ H. For u ∈ N_H(v), let
   B_u = N_H(u) \ {v}. Girth at least 5 gives three facts:
   * the sets B_u are pairwise disjoint;
   * they avoid N_H(v) ∪ {v};
   * each B_u is independent.

   So S_v = ⊔ B_u has at least k(k-1) vertices.
4. **Pentagons through v.** An edge xy inside S_v joins different blocks B_u
   and B_u', and v u x y u' is a five-cycle. Different edges give different
   five-cycles through v, because the edge opposite v determines the cycle.
5. **Turán bound.** F[S_v] has independence number at most alpha and
   |S_v| >= 2 alpha. Turán gives e(F[S_v]) >= k^2(k-1)^2/(4 alpha).
6. **Conclusion.** So every core vertex lies on at least
   k^2(k-1)^2/(4 alpha) five-cycles. Hence B ⊆ R and alpha >= |R|/k >= |B|/k.
   ∎

**Theorem 2.** Either alpha >= n/(2k), or 40 alpha P > n k^2 (k-1)^2.

*Proof.* If |B| >= n/2, Theorem 2' gives the first alternative. Otherwise
more than n/2 vertices lie on at least k^2(k-1)^2/(4 alpha) five-cycles, and
5P counts pairs (vertex, five-cycle through it). ∎

**Corollary 3.** Let 0 < delta < 1/6 and n >= n0(delta). If
alpha < n^(1/2+delta), then:

* (a) P >= n^(5/2-5delta)/700;
* (b) for every 0 <= gamma < 1/4 - 3delta/2, all but at most n^(1-gamma)
  vertices lie on at least c n^(3/2-5delta-4gamma) five-cycles, with
  c > 0 absolute.

Contrapositive: (H) holds for girth-5 graphs with at most n^(5/2-eta)/700
five-cycles. It also holds for girth-5 graphs in which at least n^(1-gamma) vertices each
lie on at most n^(3/2-eta) five-cycles, with eps any number below
min((eta - 4 gamma)/5, 1/6), provided that number is positive and
gamma < 1/4 - 3eps/2. (Here |B| < n^(1-gamma) strictly, because
alpha < n^(1/2+delta) is strict.)

*Proof.*

1. **Part (a).** Use Theorem 2 with k = floor(n^(1/2-delta)/2). Then
   k(k-1) >= 2 alpha, and n/(2k) >= n^(1/2+delta), so the first
   alternative of Theorem 2 fails and the second gives (a).
2. **Part (b).** Use Theorem 2' with k = floor(n^(1/2-delta-gamma)), which
   satisfies k(k-1) >= 2 alpha when gamma < 1/4 - 3delta/2 and n is large.
   Then |B| <= k alpha <= n^(1-gamma), and every other vertex lies on at
   least k^4(1-1/k)^2/(4 alpha) >= c n^(3/2-5delta-4gamma) five-cycles. ∎

**Comparison with the maximum.**

* Every five-cycle contains five 3-edge paths, and a 3-edge path closes in
  at most one way, since codegrees are at most one.
* So P <= e(F) Delta^2/5 <= n^(5/2+2delta), using Reiman's
  e <= (n/4)(1 + sqrt(4n-3)) and Delta <= alpha.
* So a counterexample has a pentagon count within a factor n^(7 delta) of
  the maximum. Constants are ignored in this comparison. Per vertex the
  maximum is about Delta^3 <= n^(3/2+3delta), so for small gamma > 0 all but
  n^(1-gamma) vertices are within a factor n^(8delta+4gamma) of it.

**Corollary 4: the link of a vertex is dense up to a factor n^(-8delta).** For a core vertex v and
u ≠ u' in N_H(v), the edges between B_u and B_u' form a matching, so there
are at most Delta - 1 of them.

* By step 5, the number of pairs {u,u'} ⊆ N(v) joined by a 3-edge path
  avoiding v is at least k^2(k-1)^2/(4 alpha Delta).
* With alpha < n^(1/2+delta), k as in part (a), and Delta <= alpha, this is
  at least an n^(-8delta)/c fraction of all pairs of neighbours of v.

Remark on "stability": any C4-free graph is already a partial linear space.
Its neighbourhoods are lines, and two of them share at most one vertex. So
the content of the results above lies in the pentagon density, not in the
linear-space structure.

## 5. Where the approaches to (H) break (summary)

This section is a heuristic report, not a set of theorems.

* **Structure.** Everything forced so far (degrees between n^(1/2-delta) and
  n^(1/2+delta), dense sets everywhere, codegree <= 1, near-maximal pentagon
  counts) is consistent with a random-like graph of density n^(-1/2). The
  second neighbourhood of a vertex can be almost all of V when n is about
  Delta^2, and it is again a girth-5 graph, so the neighbourhood recursion
  gains nothing.
* **Counting / hard-core / containers.** These use only local information.
  Triangle-free graphs with degree and alpha both about sqrt(n log n) exist
  (Kim's theorem on R(3,t)), and Theorem 1 shows triangles do not change the exponent. The C4
  condition is a condition on pairs at distance 2, which these methods do
  not see.
* **Random modifications (disproof side).**
  - Independent randomness at density d/n gives codegrees about
    Poisson(d^2/n), hence about d^4 four-cycles against n d edges. That only
    works up to d about n^(1/3).
  - Blow-ups, used for odd cycles and for R(4,k), contain K_{2,2}.
  - Random graphs on the blocks of designs again give Poisson codegrees.
  - Known algebraic C4-free graphs at density n^(-1/2) all have
    alpha >= n^(3/4-o(1)).
* **Special classes.**
  - Abelian Cayley graphs of girth >= 5 have degree <= 2 (two generators
    a ≠ ±b give a 4-cycle).
  - Spectral gaps give only upper bounds on alpha.
  - Cayley sum graphs of Sidon sets reduce, via arithmetic progressions, to
    long gaps in dilates of Sidon sets. Fourier uniformity cannot force
    such gaps.

## 6. Checks

* `python check.py` uses exact integer arithmetic and OR-tools CP-SAT for
  exact independence numbers (each optimal set is re-verified). It runs in
  well under five minutes and prints "ALL CHECKS PASSED". It checks:
  - Lemma 1 on the polarity graphs ER_q for q = 3, 5, 7: C4-free,
    edge-disjoint triangles, girth >= 5 after deletion, and alpha between
    alpha(G) and the exact threshold.
  - The inequality C(n,s0)^(2a) 3^(a s0) < 3^(s0^2) on a grid.
  - Every step of Theorems 2 and 2' on the resulting girth-5 graphs and on
    the Hoffman–Singleton graph (1260 five-cycles).

  Output: `check_output.txt`.
* `lean/`: `lake exe cache get`, `lake build` (Lean 4.37.1, Mathlib v4.37.1).
  The file ends with three `#print axioms` lines.

**Not verified.**

* Theorems 2, 2' and Corollaries 3 and 4 are proved on paper and spot-checked
  numerically, not in Lean.
* The novelty of Lemma 1 rests on literature searches.
* The claim that the weak Tait–Timmons form is open for arbitrary planes
  rests on the 2016 paper and searches.
