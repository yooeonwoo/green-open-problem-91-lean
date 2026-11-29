/-
Copyright 2026 Eonwoo Yoo.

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

public import Green91FKNSS.Defs
public import Green91FKNSS.Proof

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace Green91

/--
**Ferber, Kwan, Narayanan, Sah and Sawhney.** With high probability, $G(n, \frac{1}{2})$ admits a
bisection in which $n - o(n)$ vertices are friendly [FKNSS22, Theorem 1.1].
-/
theorem green_91.variants.fknss :
    ∃ f : ℕ → ℝ, f =o[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ prob n fun G ↦
        ∃ s : Finset (Fin n), s.card = n / 2 ∧ (n : ℝ) - f n ≤ numFriendly G s)
        atTop (𝓝 1) :=
  Green91Proof.fknss_proof

/--
Take a random graph $G(n, \frac{1}{2})$. Almost surely there is a bipartition of $G$ into two sets
of $\lfloor n/2 \rfloor$ and $\lceil n/2 \rceil$ vertices with the property that at least $99\%$ of
vertices have more neighbours on their own side than on the other (Füredi's 1988 question;
proved in [FKNSS22, Theorem 1.1]).
-/
theorem green_91 :
    Tendsto (fun n : ℕ ↦ prob n fun G ↦
      ∃ s : Finset (Fin n), s.card = n / 2 ∧ (99 / 100 : ℝ) * n ≤ numFriendly G s)
      atTop (𝓝 1) :=
  Green91Proof.green_91_proof

end Green91
