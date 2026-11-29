# Friendly Bisections of Random Graphs $G(n, 1/2)$ (Green's Open Problem 91) in Lean 4

Standalone Lean 4 (`v4.35.0-rc2`) formalization of Ferber–Kwan–Narayanan–Sah–Sawhney (2022, Theorem 1.1) and Ben Green's Open Problem 91 (Füredi's 1988 question), matching both `Green91.green_91.variants.fknss` and `Green91.green_91` from `google-deepmind/formal-conjectures`: with probability tending to $1$ as $n \to \infty$, the random graph $G(n, 1/2)$ admits a bisection in which $n - o(n)$ (and hence at least $99\%$) of vertices have strictly more neighbours on their own side than across.

## Proof Overview

1. **Finite counting bridge:** Express `SimpleGraph.binomialRandom (Fin n) ⟨1/2, _⟩` explicitly as the uniform counting measure on `SimpleGraph (Fin n)` of weight $2^{-\binom{n}{2}}$.
2. **Gauge-symmetric global maximizer (`E1`):** Every graph $G$ has a global maximizer $x^*$ of $\sum_{i,j} J_G(i,j) x_i x_j$, giving nonnegative friendliness at every vertex; a random sign-flip involution preserves $G(n,1/2)$ and bounds the imbalance $|\sum_i y_i| \le n^{3/5}$ w.h.p. by the exact second moment.
3. **Simultaneous anti-concentration (`E2`):** Partitioning edges between a subset $S$ of size $m$ and $S^c$ into $m$ independent rows and applying the central binomial bound $\binom{N}{\lfloor N/2 \rfloor} \le 2^N / \sqrt{N + 1}$ rules out sign vectors with $\ge m$ vertices of small nonnegative friendliness.
4. **Cut discrepancy (`E3`):** A Rademacher Hoeffding bound and union bound over all $4^n$ pairs $(U, W)$ controls cut discrepancy by $4 n^{3/2}$ w.h.p.
5. **Hypergeometric balancing:** Averaging over size-$k$ subsets removed from the larger side yields an exact $\lfloor n/2 \rfloor$-bisection with $n - o(n)$ friendly vertices (`green_91.variants.fknss`), immediately implying the $99\%$ statement (`green_91`).

## References

- Asaf Ferber, Matthew Kwan, Bhargav Narayanan, Ashwin Sah, and Mehtaab Sawhney (2022), *Friendly bisections of random graphs*, Communications of the American Mathematical Society 2, 380–416, `arXiv:2105.13337`.
- Ben Green (2024), *100 open problems*, Problem 91.
- Statement source: `google-deepmind/formal-conjectures`, `FormalConjectures/GreensOpenProblems/91.lean`.
