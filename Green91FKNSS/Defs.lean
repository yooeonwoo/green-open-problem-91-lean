/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace Green91

/--
`prob n P` is the probability that the random graph $G(n, 1/2)$ on the vertex set `Fin n` has the
property `P`. Each edge is present independently with probability $1/2$, so every graph has the
same probability $2^{-\binom{n}{2}}$.
-/
noncomputable def prob (n : ℕ) (P : SimpleGraph (Fin n) → Prop) : ENNReal :=
  SimpleGraph.binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩ {G | P G}

open scoped Classical in
/--
`friendliness G s v` is the number of neighbours of `v` on its own side minus the number of
neighbours of `v` on the other side, for the partition of the vertices into `s` and its
complement. This is the quantity $\Delta(v)$ of [FKNSS22, Section 2].
-/
noncomputable def friendliness {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n))
    (v : Fin n) : ℤ :=
  ((Finset.univ.filter fun w ↦ G.Adj v w ∧ (w ∈ s ↔ v ∈ s)).card : ℤ) -
    (Finset.univ.filter fun w ↦ G.Adj v w ∧ ¬ (w ∈ s ↔ v ∈ s)).card

open scoped Classical in
/--
`numFriendly G s` is the number of vertices that have more neighbours on their own side than on
the other side (*friendly* vertices in [FKNSS22]), for the partition of the vertices into `s` and
its complement. A vertex with equally many neighbours on both sides is not friendly.
-/
noncomputable def numFriendly {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun v ↦ 0 < friendliness G s v).card

end Green91
