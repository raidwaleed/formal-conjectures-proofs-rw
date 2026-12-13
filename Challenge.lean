/-
Copyright 2025-2026 The Formal Conjectures Authors.
Copyright 2026 Raidh Shaaz Waleed.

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

public import Mathlib

/-!
# Challenge: nine solved statements from Formal Conjectures

This module states, with `sorry`, nine `category research solved` theorems of
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
exactly as they appear there at commit `3ec29122e751ba3cff96fdc3a82ac45673ea6336`, under the same
fully qualified names:

* Green's Open Problem 22: `Green22.green_22.variants.lower_nine`;
* Erdős Problem 1127: `Erdos1127.erdos_1127.variants.erdos_hajnal`;
* Written on the Wall II, Conjecture 255:
  `WrittenOnTheWallII.GraphConjecture255.conjecture255.variants.fixed_total_domination_sharp`;
* Erdős Problem 762: `Erdos762.erdos_762.variants.steiner`;
* Written on the Wall II, Conjecture 401a: `WrittenOnTheWallII.GraphConjecture401a.conjecture401a`;
* Erdős Problem 214: `Erdos214.erdos_214.variants.egmrss` and
  `Erdos214.erdos_214.variants.juhasz_twelve_points`;
* Erdős Problem 1100: `Erdos1100.erdos_1100.variants.erdos_tenenbaum_g`;
* Erdős Problem 860: `Erdos860.erdos_860.variants.erdos_selfridge_lower`.

Formal Conjectures states these theorems against its support library
`FormalConjecturesForMathlib`. That library is not an approved Challenge dependency, so the few
definitions from it that the statements use (`PairwiseDistinctDistances`,
`SimpleGraph.cochromaticNumber`, `SimpleGraph.totalDominationNumber`,
`SimpleGraph.kDominationNumber`, the notation `ℝ²`) are copied below verbatim, with their
original docstrings and variable declarations. The problem-specific definitions are copied
verbatim from the problem files. The only changes are the omission of definitions and theorems
that the nine statements do not use, and of Formal Conjectures' `@[category ...]` and
`@[AMS ...]` attributes. Docstrings of the theorems are those of Formal Conjectures.
-/

@[expose] public section

/-! ## Definitions copied from `FormalConjecturesForMathlib` -/

section Metric

open scoped Finset

variable {X : Type*} [MetricSpace X]

/-- A set `A` in a metric space has *pairwise distinct distances* if any two pairs of distinct
points of `A` realising the same distance are equal as unordered pairs: whenever
`x, y, z, w ∈ A` with `x ≠ y`, `z ≠ w` and `dist x y = dist z w`, then `{x, y} = {z, w}`. -/
def PairwiseDistinctDistances (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
    x ≠ y → z ≠ w → dist x y = dist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

end Metric

section Cochromatic

variable {V α ι : Type*} {G : SimpleGraph V} {n : ℕ}

namespace SimpleGraph

/--
`G.Cocolorable n` means that the vertices of `G` can be colored with `n` colors so that each
color class induces either an independent set or a complete graph.
-/
def Cocolorable (G : SimpleGraph V) (n : ℕ) : Prop := ∃ coloring : V → Fin n,
  ∀ i, G.induce {v | coloring v = i} = ⊥ ∨ G.induce {v | coloring v = i} = ⊤

/--
The cochromatic number of a graph is the minimal number of colors needed to color its vertices
so that each color class induces either an independent set or a complete graph.
This is `⊤` (infinity) iff `G` isn't cocolorable with finitely many colors.

If `G` is cocolorable, then `ENat.toNat G.cochromaticNumber` is the `ℕ`-valued cochromatic number.
-/
noncomputable def cochromaticNumber (G : SimpleGraph V) : ℕ∞ := ⨅ n ∈ Set.ofPred G.Cocolorable, (n : ℕ∞)

end SimpleGraph

end Cochromatic

section Domination

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex
in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

end SimpleGraph

end Domination

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ## Green's Open Problem 22 -/

section Green22

open Finset Filter

namespace Green22

/--
The monochromatic sum-product property: a colouring $c$ of $\{1, \ldots, N\}$ has a pair $(x, y)$
with $x, y \geq 3$ such that $x + y$ and $xy$ are both in $\{1, \ldots, N\}$ and receive the same
colour.
-/
def HasMonochromaticSumProduct (N : ℕ) (r : ℕ) (coloring : Icc 1 N → Fin r) : Prop :=
  ∃ x y : ℕ, 3 ≤ x ∧ 3 ≤ y ∧
    ∃ h_sum : x + y ∈ Icc 1 N, ∃ h_prod : x * y ∈ Icc 1 N,
      coloring ⟨x + y, h_sum⟩ = coloring ⟨x * y, h_prod⟩

/--
Since $x, y \geq 3$, we must have $xy \geq 9$, so every $N$ such that all $r$-colourings of
$\{1, \ldots, N\}$ have the monochromatic sum-product property is at least $9$. In particular
$N_0(r) \geq 9$ once $N_0(r)$ is well-defined, which follows from [Mo17].

The bound is stated for every such $N$ and not as `9 ≤ N₀ r`: since `sInf ∅ = 0` in `ℕ`, the
latter is equivalent to the existence of such an $N$.
-/
theorem green_22.variants.lower_nine : ∀ r : ℕ, r ≠ 0 →
    ∀ N : ℕ, (∀ c : Icc 1 N → Fin r, HasMonochromaticSumProduct N r c) → 9 ≤ N := by
  sorry

end Green22

end Green22

/-! ## Erdős Problem 1127 -/

section Erdos1127

open Cardinal
open scoped Cardinal

namespace Erdos1127

/--
Erdős and Hajnal proved that if the continuum hypothesis fails, then in any
decomposition of $\mathbb{R}$ into countably many sets, one of the sets contains
four points determining only four distances. In particular, $\mathbb{R}$ cannot
be decomposed into countably many sets within each of which all pairwise
distances are distinct.
-/
theorem erdos_1127.variants.erdos_hajnal (hCH : ℵ_ 1 < 𝔠) :
    ¬ ∃ A : ℕ → Set ℝ,
      (⋃ i, A i) = Set.univ ∧ ∀ i, PairwiseDistinctDistances (A i) := by
  sorry

end Erdos1127

end Erdos1127

/-! ## Written on the Wall II, Conjecture 255 -/

namespace WrittenOnTheWallII.GraphConjecture255

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The maximum of $|N(e)|$ over the edges $e = uv$ of $G$, where $N(e) = N(u) \cup N(v)$ is the
union of the open neighborhoods of the two ends (WOWII definition 28). Since $u$ and $v$ are
adjacent, both belong to $N(e)$, so closed neighborhoods give the same set. The value is `0`
for a graph without edges. -/
def maxEdgeNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).sup
    fun p => (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card

/--
The constant $t/(t-1)$ of `conjecture255.variants.fixed_total_domination` is best possible
for every $t \ge 2$: for every $c > t/(t-1)$ there is a connected graph $G$ with
$\gamma_t(G) = t$ and $\gamma_t(G) \cdot \max_e |N(e)| < c\,|C|$.

For $t = 2$ the graph $K_2$ works. For $t \ge 3$ the graphs $F(t-1, s)$ of A. Manrique de Lara
Martín (2026), for $s$ large, have diameter two, every vertex a center, and $\gamma_t = t$.
-/
theorem conjecture255.variants.fixed_total_domination_sharp
    (t : ℕ) (ht : 2 ≤ t) (c : ℝ) (hc : (t : ℝ) / ((t : ℝ) - 1) < c) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.Connected ∧ G.totalDominationNumber = t ∧
        (t * maxEdgeNeighborhood G : ℝ) < c * G.center.ncard := by
  sorry

end WrittenOnTheWallII.GraphConjecture255

/-! ## Erdős Problem 762 -/

namespace Erdos762

/--
This has been disproved by Steiner [St24b], who constructed a graph $G$ with $\omega(G)=4$,
$\zeta(G)=4$, and $\chi(G)=7$.
-/
theorem erdos_762.variants.steiner :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.cliqueNum = 4 ∧ G.cochromaticNumber = 4 ∧ G.chromaticNumber = 7 := by
  sorry

end Erdos762

/-! ## Written on the Wall II, Conjecture 401a -/

namespace WrittenOnTheWallII.GraphConjecture401a

open SimpleGraph

/--
WOWII [Conjecture 401a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le 1 + \left\lfloor \frac{T}{\mathrm{disp}_{\mathrm{avg}}} \right\rfloor,$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$), $T = \max_v \mathrm{Tdist}(v)$ where
$\mathrm{Tdist}(v)$ is the sum of the distances from $v$ to all vertices, and
$\mathrm{disp}_{\mathrm{avg}}$ is the average over $v$ of the number of distinct degrees among
the neighbours of $v$.

The claim is false: Zixuan He gave a counterexample on 19 vertices. It is a clique
$h_1, \dots, h_6$, vertices $a_j$ adjacent to $h_1, \dots, h_j$ for $2 \le j \le 6$, and eight
leaves adjacent to $h_1$. Here $\gamma_2 = 10$, $T = 35$ and $\mathrm{disp}_{\mathrm{avg}} = 74/19$,
so the right side is $9$.
-/
theorem conjecture401a :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Tmax := Finset.univ.sup fun v => ∑ w, G.dist v w
      let disp : α → ℕ := fun v => ((G.neighborFinset v).image fun w => G.degree w).card
      (G.kDominationNumber 2 : ℤ) ≤
        1 + ⌊(Tmax : ℝ) / ((∑ v, disp v : ℕ) / (Fintype.card α : ℝ))⌋ := by
  sorry

end WrittenOnTheWallII.GraphConjecture401a

/-! ## Erdős Problem 214 -/

section Erdos214

open scoped Congruent EuclideanGeometry

namespace Erdos214

/-- Colouring the points of `S` blue and the points of `Sᶜ` red gives a red/blue colouring of
$\mathbb{R}^2$; it is unit-distance-avoiding if no two blue points are distance $1$ apart. -/
def UnitDistanceAvoiding (S : Set ℝ²) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y ≠ 1

/-- Any unit-distance-avoiding colouring contains a congruent red copy of every set of `n`
points. -/
def HasRedCopies (n : ℕ) : Prop :=
  ∀ S : Set ℝ², UnitDistanceAvoiding S → ∀ K : Fin n → ℝ², Function.Injective K →
    ∃ p : Fin n → ℝ², (∀ i, p i ∈ Sᶜ) ∧ (p ≅ K)

/-- The largest integer `k` such that any unit-distance-avoiding colouring contains a congruent
red copy of every set of `k` points. -/
noncomputable def k : ℕ := sSup {n | HasRedCopies n}

/--
Erdős, Graham, Montgomery, Rothschild, Spencer, and Straus [EGMRSS75] had earlier showed that
$3\leq k\leq 10^{12}$.
-/
theorem erdos_214.variants.egmrss : 3 ≤ k ∧ k ≤ 10 ^ 12 := by
  sorry

/--
Juhász [Ju79] also improved the upper bound to $k\leq 11$.
-/
theorem erdos_214.variants.juhasz_twelve_points : ¬ HasRedCopies 12 := by
  sorry

end Erdos214

end Erdos214

/-! ## Erdős Problem 1100 -/

section Erdos1100

open Filter Asymptotics
open scoped ArithmeticFunction.omega

namespace Erdos1100

/-- $\tau_\perp(n)$ is the number of indices $i$ such that the divisors $d_i<d_{i+1}$ of $n$ that
are consecutive in increasing order are coprime. As in `Erdos1099`, `Nat.nth (· ∣ n) i` is the
$(i+1)$-th smallest divisor of `n` (counting from $0$), and `i` runs over the $\tau(n)-1$ pairs of
consecutive divisors. For $n = 0$ and $n = 1$ there are no such pairs and the value is $0$. -/
noncomputable def tauPerp (n : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))).card

/-- $g(k)$ is the maximum of $\tau_\perp(n)$ over the squarefree $n$ with $\omega(n)=k$. The set of
values is nonempty (take $n$ a product of $k$ distinct primes) and bounded by $2^k$, because
$\tau_\perp(n)<\tau(n)=2^k$, so `sSup` is a true maximum. -/
noncomputable def g (k : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = t}

/--
For squarefree $n$ with $\omega(n)=k$ the bound $f(n)\leq 3\tau(n)B_1^{\omega_1(n)}$ of
[ErTe89, Theorem 1, (1.3), p. 287], with $B_1=3\cdot 2^{-5/3}$, gives
$$g(k)\leq 3\left(3\cdot 2^{-2/3}\right)^k,$$
and $3\cdot 2^{-2/3}=1.88988\ldots<2$.
-/
theorem erdos_1100.variants.erdos_tenenbaum_g (k : ℕ) :
    (g k : ℝ) ≤ 3 * (3 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ k := by
  sorry

end Erdos1100

end Erdos1100

/-! ## Erdős Problem 860 -/

section Erdos860

open Filter Asymptotics

namespace Erdos860

/-- There are distinct integers $a_1,\ldots,a_{\pi(n)}$ in the open interval $(m,m+L)$ such that
$p_i \mid a_i$ for every $1 \leq i \leq \pi(n)$, where $p_i$ is the $i$th prime. Primes are
indexed from $0$ by `Nat.nth Nat.Prime`, so $p_i$ is `Nat.nth Nat.Prime (i - 1)`. -/
def HasPrimeMultiples (n m L : ℕ) : Prop :=
  ∃ a : Fin (Nat.primeCounting n) → ℕ,
    Function.Injective a ∧ ∀ i, m < a i ∧ a i < m + L ∧ Nat.nth Nat.Prime i.val ∣ a i

/-- $h(n)$: the least $L$ such that for every $m \geq 1$ the open interval $(m,m+L)$ contains
distinct integers $a_1,\ldots,a_{\pi(n)}$ with $p_i \mid a_i$, where $p_i$ is the $i$th prime.
The set of such $L$ is nonempty: $L = n\pi(n)+1$ works, since each $p_i \leq n$ has at least
$\pi(n)$ multiples in $(m,m+L)$, so the $a_i$ can be chosen one by one. So `sInf` is the true
minimum. For $n < 2$ there are no primes and $h(n) = 0$. -/
noncomputable def h (n : ℕ) : ℕ :=
  sInf {L : ℕ | ∀ m, 1 ≤ m → HasPrimeMultiples n m L}

/--
Erdős and Selfridge proved $h(n)>(3-o(1))n$.

[ErPo80, (19), p. 159] states this as $\limsup h(n)/n \geq 3$, that is, it holds for infinitely
many $n$. We state that form.
-/
theorem erdos_860.variants.erdos_selfridge_lower :
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop, (3 - ε) * n ≤ (h n : ℝ) := by
  sorry

end Erdos860

end Erdos860
