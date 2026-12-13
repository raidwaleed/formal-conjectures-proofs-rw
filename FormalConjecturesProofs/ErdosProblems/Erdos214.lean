/-
Copyright 2026 The Formal Conjectures Authors.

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
public import FormalConjecturesProofs.Shared.Geometry.Plane2D

/-!
# Erdős Problem 214

*References:*
- [erdosproblems.com/214](https://www.erdosproblems.com/214)
- [CsTo94] Csizmadia, György and Tóth, Géza, *Note on a Ramsey-type problem in geometry*.
  J. Combin. Theory Ser. A (1994), 302-306.
- [EGMRSS75] Erdős, P. and Graham, R. L. and Montgomery, P. and Rothschild, B. L. and Spencer, J.
  and Straus, E. G., *Euclidean Ramsey theorems. II*. (1975), 529-557.
- [Ju79] Juhász, Rozália, *Ramsey type theorems in the plane*. J. Combin. Theory Ser. A (1979),
  152-160.
-/

@[expose] public section

open scoped Congruent EuclideanGeometry

namespace Erdos214

/-- The four vertices of a unit square. -/
def unitSquare : Fin 4 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]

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



private theorem hasRedCopies_three : HasRedCopies 3 := by
  classical
  have hdist2 : ∀ x y : ℝ², dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := fun x y => by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.dist_eq]
  intro S hS K _
  let s : ℝ := Real.sqrt 3
  let t : ℝ := Real.sqrt 11
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht : t ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  let rot : ℝ² → ℝ² := fun v => !₂[(5 * v 0 - t * v 1) / 6, (t * v 0 + 5 * v 1) / 6]
  have hrot : ∀ v w : ℝ², dist (rot v) (rot w) = dist v w := fun v w => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hdist2, hdist2]
    simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination ((v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2) * (1 / 36 : ℝ) * ht
  let p0 : ℝ² := !₂[0, 0]
  let p1 : ℝ² := !₂[1 / 2, s / 2]
  let p2 : ℝ² := !₂[-1 / 2, s / 2]
  let p3 : ℝ² := !₂[0, s]
  let M : Fin 7 → ℝ² := ![p0, p1, p2, p3, rot p1, rot p2, rot p3]
  have hrot0 : rot p0 = p0 := by
    ext i; fin_cases i <;> simp [rot, p0]
  have hunit : ∀ v w : ℝ², (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 = 1 → dist v w = 1 :=
    fun v w h => by rw [← sq_eq_sq₀ dist_nonneg zero_le_one, one_pow, hdist2]; exact h
  have hd01 : dist p0 p1 = 1 := hunit _ _ (by simp [p0, p1]; linear_combination (1 / 4 : ℝ) * hs)
  have hd02 : dist p0 p2 = 1 := hunit _ _ (by simp [p0, p2]; linear_combination (1 / 4 : ℝ) * hs)
  have hd12 : dist p1 p2 = 1 := hunit _ _ (by simp [p1, p2]; norm_num)
  have hd13 : dist p1 p3 = 1 := hunit _ _ (by simp [p1, p3]; linear_combination (1 / 4 : ℝ) * hs)
  have hd23 : dist p2 p3 = 1 := hunit _ _ (by simp [p2, p3]; linear_combination (1 / 4 : ℝ) * hs)
  have hd36 : dist p3 (rot p3) = 1 := hunit _ _ (by
    simp [p3, rot]; linear_combination (1 / 36 : ℝ) * s ^ 2 * ht + (1 / 3 : ℝ) * hs)
  have hcard : ∀ x : ℝ², (Finset.univ.filter fun m : Fin 7 => M m + x ∈ S).card ≤ 2 := by
    intro x
    have hne : ∀ i j : Fin 7, dist (M i) (M j) = 1 →
        ¬ (M i + x ∈ S ∧ M j + x ∈ S) := fun i j hd ⟨hi, hj⟩ =>
      hS _ hi _ hj (by simpa [dist_add_right] using hd)
    have h01 := hne 0 1 hd01
    have h02 := hne 0 2 hd02
    have h12 := hne 1 2 hd12
    have h13 := hne 1 3 hd13
    have h23 := hne 2 3 hd23
    have h04 := hne 0 4 (by simpa [M, hrot0] using (hrot p0 p1).trans hd01)
    have h05 := hne 0 5 (by simpa [M, hrot0] using (hrot p0 p2).trans hd02)
    have h45 := hne 4 5 (by simpa [M] using (hrot p1 p2).trans hd12)
    have h46 := hne 4 6 (by simpa [M] using (hrot p1 p3).trans hd13)
    have h56 := hne 5 6 (by simpa [M] using (hrot p2 p3).trans hd23)
    have h36 := hne 3 6 hd36
    rw [Finset.card_filter, Fin.sum_univ_seven]
    by_cases h0 : M 0 + x ∈ S
    · have h1 : M 1 + x ∉ S := fun h => h01 ⟨h0, h⟩
      have h2 : M 2 + x ∉ S := fun h => h02 ⟨h0, h⟩
      have h4 : M 4 + x ∉ S := fun h => h04 ⟨h0, h⟩
      have h5 : M 5 + x ∉ S := fun h => h05 ⟨h0, h⟩
      simp only [h0, h1, h2, h4, h5, ↓reduceIte]
      by_cases h3 : M 3 + x ∈ S
      · have h6 : M 6 + x ∉ S := fun h => h36 ⟨h3, h⟩; simp [h3, h6]
      · split_ifs <;> omega
    · simp only [h0, ↓reduceIte]
      have h123 : (if M 1 + x ∈ S then 1 else 0) + (if M 2 + x ∈ S then 1 else 0) +
          (if M 3 + x ∈ S then 1 else 0) ≤ 1 := by
        by_cases h1 : M 1 + x ∈ S
        · have h2 : M 2 + x ∉ S := fun h => h12 ⟨h1, h⟩
          have h3 : M 3 + x ∉ S := fun h => h13 ⟨h1, h⟩
          simp [h1, h2, h3]
        · by_cases h2 : M 2 + x ∈ S
          · have h3 : M 3 + x ∉ S := fun h => h23 ⟨h2, h⟩
            simp [h1, h2, h3]
          · split_ifs <;> omega
      have h456 : (if M 4 + x ∈ S then 1 else 0) + (if M 5 + x ∈ S then 1 else 0) +
          (if M 6 + x ∈ S then 1 else 0) ≤ 1 := by
        by_cases h4 : M 4 + x ∈ S
        · have h5 : M 5 + x ∉ S := fun h => h45 ⟨h4, h⟩
          have h6 : M 6 + x ∉ S := fun h => h46 ⟨h4, h⟩
          simp [h4, h5, h6]
        · by_cases h5 : M 5 + x ∈ S
          · have h6 : M 6 + x ∉ S := fun h => h56 ⟨h5, h⟩
            simp [h4, h5, h6]
          · split_ifs <;> omega
      omega
  have hlt : (Finset.univ.filter fun m : Fin 7 => ∃ i : Fin 3, M m + K i ∈ S).card < 7 := by
    calc (Finset.univ.filter fun m : Fin 7 => ∃ i : Fin 3, M m + K i ∈ S).card
        ≤ (Finset.univ.biUnion fun i : Fin 3 =>
            Finset.univ.filter fun m : Fin 7 => M m + K i ∈ S).card := by
          refine Finset.card_le_card fun m hm => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hm ⊢
          exact hm
      _ ≤ ∑ i : Fin 3, (Finset.univ.filter fun m : Fin 7 => M m + K i ∈ S).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin 3, 2 := Finset.sum_le_sum fun i _ => hcard (K i)
      _ < 7 := by norm_num
  obtain ⟨m, hm⟩ : ∃ m : Fin 7, ∀ i : Fin 3, M m + K i ∉ S := by
    by_contra hall; push Not at hall
    have h7 :
        (Finset.univ.filter fun m : Fin 7 => ∃ i : Fin 3, M m + K i ∈ S) = Finset.univ := by
      ext m; simp [hall m]
    rw [h7, Finset.card_univ, Fintype.card_fin] at hlt
    exact lt_irrefl 7 hlt
  exact ⟨fun i => M m + K i, hm,
    congruent_iff_dist_eq.mpr fun i j => by simp [dist_add_left]⟩

private theorem orth_norm_sq {e₀ e₁ v : ℝ²} (he0 : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1)
    (he1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1) (he01 : e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1 = 0) :
    (v 0 * e₀ 0 + v 1 * e₀ 1) ^ 2 + (v 0 * e₁ 0 + v 1 * e₁ 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  have hdet : (e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0) ^ 2 = 1 := by
    have hlag : (e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0) ^ 2 + (e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1) ^ 2 =
        (e₀ 0 ^ 2 + e₀ 1 ^ 2) * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by ring
    rw [he0, he1, he01] at hlag; linarith
  rcases sq_eq_one_iff.mp hdet with hd | hd
  · have hsq : (e₁ 0 + e₀ 1) ^ 2 + (e₁ 1 - e₀ 0) ^ 2 = 0 := by linarith [he0, he1, hd]
    have h1 : e₁ 0 = -e₀ 1 := by nlinarith
    have h2 : e₁ 1 = e₀ 0 := by nlinarith
    rw [h1, h2]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * he0
  · have hsq : (e₁ 0 - e₀ 1) ^ 2 + (e₁ 1 + e₀ 0) ^ 2 = 0 := by linarith [he0, he1, hd]
    have h1 : e₁ 0 = e₀ 1 := by nlinarith
    have h2 : e₁ 1 = -e₀ 0 := by nlinarith
    rw [h1, h2]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * he0

private theorem not_hasRedCopies_1600 : ¬ HasRedCopies 1600 := by
  have hdist2 : ∀ x y : ℝ², dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := fun x y => by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.dist_eq]
  intro hH
  let S : Set ℝ² := {x | ∃ a b : ℤ,
    0 ≤ x 0 - 2 * a ∧ x 0 - 2 * a < 1 / 2 ∧ 0 ≤ x 1 - 2 * b ∧ x 1 - 2 * b < 1 / 2}
  have hS : UnitDistanceAvoiding S := by
    rintro x ⟨a, b, ha1, ha2, hb1, hb2⟩ y ⟨a', b', ha1', ha2', hb1', hb2'⟩ hd
    have hd2 : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = 1 := by
      rw [← hdist2, hd, one_pow]
    by_cases ha : a = a'
    · by_cases hb : b = b'
      · subst ha hb; nlinarith
      · have : (1 : ℝ) ≤ |(b : ℝ) - b'| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hb)
        rcases abs_cases ((b : ℝ) - b') with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
    · have : (1 : ℝ) ≤ |(a : ℝ) - a'| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ha)
      rcases abs_cases ((a : ℝ) - a') with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
  let K : Fin 1600 → ℝ² := fun idx =>
    !₂[((idx.val / 40 : ℕ) : ℝ) / 10, ((idx.val % 40 : ℕ) : ℝ) / 10]
  have hK_inj : Function.Injective K := by
    intro i j hij
    have h0 : ((i.val / 40 : ℕ) : ℝ) / 10 = ((j.val / 40 : ℕ) : ℝ) / 10 := by
      simpa [K] using congrArg (fun v : ℝ² => v 0) hij
    have h1 : ((i.val % 40 : ℕ) : ℝ) / 10 = ((j.val % 40 : ℕ) : ℝ) / 10 := by
      simpa [K] using congrArg (fun v : ℝ² => v 1) hij
    have h0' : i.val / 40 = j.val / 40 :=
      Nat.cast_injective (by linarith : ((i.val / 40 : ℕ) : ℝ) = ((j.val / 40 : ℕ) : ℝ))
    have h1' : i.val % 40 = j.val % 40 :=
      Nat.cast_injective (by linarith : ((i.val % 40 : ℕ) : ℝ) = ((j.val % 40 : ℕ) : ℝ))
    exact Fin.ext (by omega)
  obtain ⟨p, hp, hcong⟩ := hH S hS K hK_inj
  have hd_eq : ∀ i j : Fin 1600, dist (p i) (p j) ^ 2 = dist (K i) (K j) ^ 2 := fun i j => by
    rw [congruent_iff_dist_eq.mp hcong i j]
  let o : ℝ² := p 0
  let e₀ : ℝ² := (10 : ℝ) • (p 40 - p 0)
  let e₁ : ℝ² := (10 : ℝ) • (p 1 - p 0)
  have he0 : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1 := by
    have h1 := hd_eq 40 0; rw [hdist2, hdist2] at h1
    norm_num [K] at h1
    simp only [e₀, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination 100 * h1
  have he1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h1 := hd_eq 1 0; rw [hdist2, hdist2] at h1
    norm_num [K] at h1
    simp only [e₁, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination 100 * h1
  have he01 : e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1 = 0 := by
    have h1 := hd_eq 40 1; rw [hdist2, hdist2] at h1
    norm_num [K] at h1
    simp only [e₀, e₁, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at he0 he1 ⊢
    linear_combination (1 / 2 : ℝ) * he0 + (1 / 2 : ℝ) * he1 - 50 * h1
  have hdot0 : ∀ idx : Fin 1600,
      (p idx 0 - o 0) * e₀ 0 + (p idx 1 - o 1) * e₀ 1 = K idx 0 := fun idx => by
    have h1 := hd_eq idx 0; have h2 := hd_eq idx 40
    rw [hdist2, hdist2] at h1 h2
    simp only [K, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 ⊢
    norm_num at h1 h2
    simp only [o, e₀, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at he0 ⊢
    linear_combination 5 * (h1 - h2) + (1 / 20 : ℝ) * he0
  have hdot1 : ∀ idx : Fin 1600,
      (p idx 0 - o 0) * e₁ 0 + (p idx 1 - o 1) * e₁ 1 = K idx 1 := fun idx => by
    have h1 := hd_eq idx 0; have h2 := hd_eq idx 1
    rw [hdist2, hdist2] at h1 h2
    simp only [K, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 ⊢
    norm_num at h1 h2
    simp only [o, e₁, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at he1 ⊢
    linear_combination 5 * (h1 - h2) + (1 / 20 : ℝ) * he1
  let c : ℝ² := o + (2 : ℝ) • e₀ + (2 : ℝ) • e₁
  let a : ℤ := ⌊(c 0 - 1 / 4) / 2 + 1 / 2⌋
  let b : ℤ := ⌊(c 1 - 1 / 4) / 2 + 1 / 2⌋
  let q : ℝ² := !₂[2 * (a : ℝ) + 1 / 4, 2 * (b : ℝ) + 1 / 4]
  have hqa : |q 0 - c 0| ≤ 1 := by
    have h1 := Int.floor_le ((c 0 - 1 / 4) / 2 + 1 / 2)
    have h2 := Int.lt_floor_add_one ((c 0 - 1 / 4) / 2 + 1 / 2)
    rw [abs_le]; simp only [q, Matrix.cons_val_zero]; constructor <;> linarith
  have hqb : |q 1 - c 1| ≤ 1 := by
    have h1 := Int.floor_le ((c 1 - 1 / 4) / 2 + 1 / 2)
    have h2 := Int.lt_floor_add_one ((c 1 - 1 / 4) / 2 + 1 / 2)
    rw [abs_le]; simp only [q, Matrix.cons_val_one, Matrix.cons_val_zero]
    constructor <;> linarith
  let u0 : ℝ := (q 0 - o 0) * e₀ 0 + (q 1 - o 1) * e₀ 1
  let u1 : ℝ := (q 0 - o 0) * e₁ 0 + (q 1 - o 1) * e₁ 1
  have hu_dist : (u0 - 2) ^ 2 + (u1 - 2) ^ 2 ≤ 2 := by
    have h1 := orth_norm_sq (v := q - c) he0 he1 he01
    have hc0 : (q - c) 0 * e₀ 0 + (q - c) 1 * e₀ 1 = u0 - 2 := by
      simp only [u0, c, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -2 * he0 - 2 * he01
    have hc1 : (q - c) 0 * e₁ 0 + (q - c) 1 * e₁ 1 = u1 - 2 := by
      simp only [u1, c, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination -2 * he01 - 2 * he1
    rw [hc0, hc1] at h1
    simp only [PiLp.sub_apply] at h1
    rw [abs_le] at hqa hqb
    nlinarith only [h1, hqa, hqb]
  have hu0 : 0 ≤ u0 ∧ u0 < 4 := ⟨by nlinarith only [hu_dist], by nlinarith only [hu_dist]⟩
  have hu1 : 0 ≤ u1 ∧ u1 < 4 := ⟨by nlinarith only [hu_dist], by nlinarith only [hu_dist]⟩
  let i₀ : ℕ := ⌊10 * u0⌋₊
  let j₀ : ℕ := ⌊10 * u1⌋₊
  have hi₀ : i₀ < 40 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
  have hj₀ : j₀ < 40 := (Nat.floor_lt (by linarith)).mpr (by push_cast; linarith)
  let idx : Fin 1600 := ⟨i₀ * 40 + j₀, by omega⟩
  have hKu0 : |K idx 0 - u0| ≤ 1 / 10 := by
    have h1 : (i₀ : ℝ) ≤ 10 * u0 := Nat.floor_le (by linarith)
    have h2 : 10 * u0 < (i₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hdiv : idx.val / 40 = i₀ := by simp only [idx]; omega
    rw [abs_le]; simp only [K, hdiv, Matrix.cons_val_zero]; constructor <;> linarith
  have hKu1 : |K idx 1 - u1| ≤ 1 / 10 := by
    have h1 : (j₀ : ℝ) ≤ 10 * u1 := Nat.floor_le (by linarith)
    have h2 : 10 * u1 < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmod : idx.val % 40 = j₀ := by simp only [idx]; omega
    rw [abs_le]; simp only [K, hmod, Matrix.cons_val_one, Matrix.cons_val_zero]
    constructor <;> linarith
  have hpq : (p idx 0 - q 0) ^ 2 + (p idx 1 - q 1) ^ 2 ≤ 1 / 50 := by
    have h1 := orth_norm_sq (v := p idx - q) he0 he1 he01
    have h2 : (p idx - q) 0 * e₀ 0 + (p idx - q) 1 * e₀ 1 = K idx 0 - u0 := by
      have := hdot0 idx
      simp only [u0, PiLp.sub_apply]; linarith
    have h3 : (p idx - q) 0 * e₁ 0 + (p idx - q) 1 * e₁ 1 = K idx 1 - u1 := by
      have := hdot1 idx
      simp only [u1, PiLp.sub_apply]; linarith
    rw [h2, h3] at h1
    simp only [PiLp.sub_apply] at h1
    rw [abs_le] at hKu0 hKu1
    nlinarith only [h1, hKu0, hKu1]
  have hmem : p idx ∈ S := by
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one] at hpq
    set x0 : ℝ := p idx 0 - (2 * (a : ℝ) + 1 / 4)
    set x1 : ℝ := p idx 1 - (2 * (b : ℝ) + 1 / 4)
    have h0 : -1 / 4 < x0 ∧ x0 < 1 / 4 := ⟨by nlinarith only [hpq], by nlinarith only [hpq]⟩
    have h1 : -1 / 4 < x1 ∧ x1 < 1 / 4 := ⟨by nlinarith only [hpq], by nlinarith only [hpq]⟩
    dsimp only [x0, x1] at h0 h1
    exact ⟨a, b, by linarith, by linarith, by linarith, by linarith⟩
  exact hp idx hmem

/--
Erdős, Graham, Montgomery, Rothschild, Spencer, and Straus [EGMRSS75] had earlier showed that
$3\leq k\leq 10^{12}$.
-/
theorem erdos_214.variants.egmrss : 3 ≤ k ∧ k ≤ 10 ^ 12 := by
  have hdown : ∀ {m n : ℕ}, HasRedCopies m → n ≤ m → HasRedCopies n := by
    intro m n hm hnm S hS K hK
    let R : ℝ := 1 + ∑ i : Fin n, ‖K i‖
    let K' : Fin m → ℝ² := fun j =>
      if hj : j.val < n then K ⟨j.val, hj⟩ else !₂[R + (j.val : ℝ), 0]
    have hK'_inj : Function.Injective K' := by
      intro i j hij
      dsimp only [K'] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by simpa using congrArg Fin.val (hK hij))
      · have hnorm : ‖K ⟨i.val, hi⟩‖ < R := by
          have : ‖K ⟨i.val, hi⟩‖ ≤ ∑ l : Fin n, ‖K l‖ :=
            Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
          linarith
        have hge : R ≤ ‖!₂[R + (j.val : ℝ), 0]‖ := by
          have hR : 0 ≤ R + (j.val : ℝ) := by
            have : 0 ≤ ∑ l : Fin n, ‖K l‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
            positivity
          have : ‖!₂[R + (j.val : ℝ), 0]‖ ^ 2 = (R + (j.val : ℝ)) ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
            simp
          nlinarith [norm_nonneg (!₂[R + (j.val : ℝ), 0])]
        rw [hij] at hnorm; linarith
      · have hnorm : ‖K ⟨j.val, hj⟩‖ < R := by
          have : ‖K ⟨j.val, hj⟩‖ ≤ ∑ l : Fin n, ‖K l‖ :=
            Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
          linarith
        have hge : R ≤ ‖!₂[R + (i.val : ℝ), 0]‖ := by
          have hR : 0 ≤ R + (i.val : ℝ) := by
            have : 0 ≤ ∑ l : Fin n, ‖K l‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
            positivity
          have : ‖!₂[R + (i.val : ℝ), 0]‖ ^ 2 = (R + (i.val : ℝ)) ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
            simp
          nlinarith [norm_nonneg (!₂[R + (i.val : ℝ), 0])]
        rw [← hij] at hnorm; linarith
      · have h0 : R + (i.val : ℝ) = R + (j.val : ℝ) := by
          simpa using congrArg (fun v : ℝ² => v 0) hij
        exact Fin.ext (Nat.cast_injective (by linarith : (i.val : ℝ) = j.val))
    obtain ⟨p', hp', hcong'⟩ := hm S hS K' hK'_inj
    refine ⟨fun i => p' (Fin.castLE hnm i), fun i => hp' _, ?_⟩
    rw [congruent_iff_dist_eq] at hcong' ⊢
    intro i j
    simpa [K', i.isLt, j.isLt] using hcong' (Fin.castLE hnm i) (Fin.castLE hnm j)
  have hbdd : BddAbove {n | HasRedCopies n} := ⟨1600, fun n hn => by
    by_contra hgt; exact not_hasRedCopies_1600 (hdown hn (by omega))⟩
  exact ⟨le_csSup hbdd hasRedCopies_three,
    (csSup_le (a := 1600) ⟨3, hasRedCopies_three⟩ fun n hn => by
      by_contra hgt; exact not_hasRedCopies_1600 (hdown hn (by omega))).trans (by norm_num)⟩





private theorem orth_norm_sq_juhasz {e₀ e₁ v : ℝ²} (he0 : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1)
    (he1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1) (he01 : e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1 = 0) :
    (v 0 * e₀ 0 + v 1 * e₀ 1) ^ 2 + (v 0 * e₁ 0 + v 1 * e₁ 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  have hdet : (e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0) ^ 2 = 1 := by
    have hlag : (e₀ 0 * e₁ 1 - e₀ 1 * e₁ 0) ^ 2 + (e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1) ^ 2 =
        (e₀ 0 ^ 2 + e₀ 1 ^ 2) * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by ring
    rw [he0, he1, he01] at hlag; linarith
  rcases sq_eq_one_iff.mp hdet with hd | hd
  · have hsq : (e₁ 0 + e₀ 1) ^ 2 + (e₁ 1 - e₀ 0) ^ 2 = 0 := by linarith [he0, he1, hd]
    have h1 : e₁ 0 = -e₀ 1 := by nlinarith
    have h2 : e₁ 1 = e₀ 0 := by nlinarith
    rw [h1, h2]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * he0
  · have hsq : (e₁ 0 - e₀ 1) ^ 2 + (e₁ 1 + e₀ 0) ^ 2 = 0 := by linarith [he0, he1, hd]
    have h1 : e₁ 0 = e₀ 1 := by nlinarith
    have h2 : e₁ 1 = -e₀ 0 := by nlinarith
    rw [h1, h2]; linear_combination (v 0 ^ 2 + v 1 ^ 2) * he0

private theorem nine_point_cover_pos {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u)
    (hR : u ^ 2 + v ^ 2 ≤ 4 / 3) :
    u ^ 2 + v ^ 2 < 1 / 4 ∨ (u - 7 / 8) ^ 2 + v ^ 2 < 1 / 4 ∨
      (u - 5 / 8) ^ 2 + (v - 5 / 8) ^ 2 < 1 / 4 := by
  by_cases h0 : u ^ 2 + v ^ 2 < 1 / 4
  · exact Or.inl h0
  push Not at h0
  by_cases hslope : v ≤ 2 / 5 * u
  · refine Or.inr (Or.inl ?_)
    by_cases hu : u ≤ 53 / 50
    · nlinarith [sq_nonneg (u - 7 / 8), sq_nonneg (2 / 5 * u - v)]
    · nlinarith
  · refine Or.inr (Or.inr ?_)
    push Not at hslope
    have hsq : 49 * (u ^ 2 + v ^ 2) ≤ 29 * (u + v) ^ 2 := by
      have : 0 ≤ (5 * v - 2 * u) * (5 * u - 2 * v) := mul_nonneg (by linarith) (by linarith)
      linarith
    by_cases hs : u + v ≤ 3 / 2
    · nlinarith [sq_nonneg (u + v - 1)]
    · nlinarith

private theorem hex_lattice_cover (o : ℝ²) :
    ∃ a b : ℤ, (o 0 - (2 * (a : ℝ) + (b : ℝ))) ^ 2 +
      (o 1 - Real.sqrt 3 * (b : ℝ)) ^ 2 ≤ 4 / 3 := by
  let w : ℝ := Real.sqrt 3
  have hw2 : w ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by norm_num)
  let b₀ : ℤ := ⌊o 1 / w + 1 / 2⌋
  let a₀ : ℤ := ⌊(o 0 - (b₀ : ℝ)) / 2 + 1 / 2⌋
  set x : ℝ := o 0 - (2 * (a₀ : ℝ) + (b₀ : ℝ))
  set y : ℝ := o 1 - w * (b₀ : ℝ)
  have hx : |x| ≤ 1 := by
    have h1 := Int.floor_le ((o 0 - (b₀ : ℝ)) / 2 + 1 / 2)
    have h2 := Int.lt_floor_add_one ((o 0 - (b₀ : ℝ)) / 2 + 1 / 2)
    rw [abs_le]; constructor <;> linarith
  have hy : |y| ≤ w / 2 := by
    have h1 := Int.floor_le (o 1 / w + 1 / 2)
    have h2 := Int.lt_floor_add_one (o 1 / w + 1 / 2)
    rw [abs_le]
    constructor
    · have := (le_div_iff₀ hw_pos).mp (by linarith : (b₀ : ℝ) - 1 / 2 ≤ o 1 / w)
      linarith
    · have := (div_le_iff₀ hw_pos).mp (by linarith : o 1 / w ≤ (b₀ : ℝ) + 1 / 2)
      linarith
  by_cases hxy : |x| + w * |y| ≤ 2
  · refine ⟨a₀, b₀, ?_⟩
    change x ^ 2 + y ^ 2 ≤ 4 / 3
    rw [← sq_abs x, ← sq_abs y]
    by_cases hwy : w * |y| ≤ 1
    · have hwy2 : 3 * |y| ^ 2 ≤ 1 := by
        have : (w * |y|) ^ 2 ≤ 1 := by
          nlinarith only [mul_nonneg hw_pos.le (abs_nonneg y), hwy]
        linear_combination this - |y| ^ 2 * hw2
      nlinarith only [hx, hwy2, abs_nonneg x]
    · push Not at hwy
      have h1 : |x| ≤ 2 - w * |y| := by linarith
      have h2 : |x| ^ 2 ≤ (2 - w * |y|) ^ 2 := by nlinarith only [abs_nonneg x, h1]
      have h3 : (2 - w * |y|) ^ 2 + |y| ^ 2 = 4 * (|y| - w / 2) ^ 2 + 1 := by
        linear_combination (|y| ^ 2 - 1) * hw2
      have h4 : w / 3 ≤ |y| := by nlinarith only [hw2, hw_pos, hwy]
      have h5 : (|y| - w / 2) ^ 2 ≤ 1 / 12 := by
        have : (|y| - w / 2) ^ 2 ≤ (w / 6) ^ 2 := by nlinarith only [hy, h4]
        linear_combination this + (1 / 36 : ℝ) * hw2
      linarith
  · push Not at hxy
    let sy : ℤ := if 0 ≤ y then 1 else -1
    let a₁ : ℤ := if 0 ≤ y then (if 0 ≤ x then a₀ else a₀ - 1)
      else (if 0 ≤ x then a₀ + 1 else a₀)
    refine ⟨a₁, b₀ + sy, ?_⟩
    have hx' : (o 0 - (2 * (a₁ : ℝ) + ((b₀ + sy : ℤ) : ℝ))) ^ 2 = (1 - |x|) ^ 2 := by
      dsimp only [a₁, sy]
      split_ifs with hy0 hx0 hx0
      · rw [abs_of_nonneg hx0]; push_cast; dsimp only [x]; ring
      · rw [abs_of_neg (not_le.mp hx0)]; push_cast; dsimp only [x]; ring
      · rw [abs_of_nonneg hx0]; push_cast; dsimp only [x]; ring
      · rw [abs_of_neg (not_le.mp hx0)]; push_cast; dsimp only [x]; ring
    have hy' : (o 1 - w * ((b₀ + sy : ℤ) : ℝ)) ^ 2 = (w - |y|) ^ 2 := by
      dsimp only [sy]
      split_ifs with hy0
      · rw [abs_of_nonneg hy0]; push_cast; dsimp only [y]; ring
      · rw [abs_of_neg (not_le.mp hy0)]; push_cast; dsimp only [y]; ring
    change (o 0 - (2 * (a₁ : ℝ) + ((b₀ + sy : ℤ) : ℝ))) ^ 2 +
      (o 1 - w * ((b₀ + sy : ℤ) : ℝ)) ^ 2 ≤ 4 / 3
    rw [hx', hy']
    have h1 : 1 - |x| ≤ w * |y| - 1 := by linarith
    have h2 : (1 - |x|) ^ 2 ≤ (w * |y| - 1) ^ 2 := by nlinarith only [hx, h1]
    have h3 : (w * |y| - 1) ^ 2 + (w - |y|) ^ 2 = 4 * (|y| - w / 2) ^ 2 + 1 := by
      linear_combination |y| ^ 2 * hw2
    have h4 : w / 3 ≤ |y| := by nlinarith only [hw2, hw_pos, hx, hxy]
    have h5 : (|y| - w / 2) ^ 2 ≤ 1 / 12 := by
      have : (|y| - w / 2) ^ 2 ≤ (w / 6) ^ 2 := by nlinarith only [hy, h4]
      linear_combination this + (1 / 36 : ℝ) * hw2
    linarith

/--
Juhász [Ju79] also improved the upper bound to $k\leq 11$.
-/
theorem erdos_214.variants.juhasz_twelve_points : ¬ HasRedCopies 12 := by
  have hdist2 : ∀ x y : ℝ², dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := fun x y => by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.dist_eq]
  intro hH
  let w : ℝ := Real.sqrt 3
  have hw2 : w ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by norm_num)
  let L : ℤ → ℤ → ℝ² := fun a b => !₂[2 * (a : ℝ) + (b : ℝ), w * (b : ℝ)]
  let S : Set ℝ² := {x | ∃ a b : ℤ, dist x (L a b) < 1 / 2}
  have hS : UnitDistanceAvoiding S := by
    rintro x ⟨a, b, hx⟩ y ⟨a', b', hy⟩ hd
    by_cases h : a = a' ∧ b = b'
    · rcases h with ⟨rfl, rfl⟩
      have := dist_triangle_right x y (L a b)
      linarith
    · have hL : 2 ≤ dist (L a b) (L a' b') := by
        have hne : a - a' ≠ 0 ∨ b - b' ≠ 0 := by
          by_contra h0; push Not at h0; exact h ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩
        have hint : (1 : ℤ) ≤ (a - a') ^ 2 + (a - a') * (b - b') + (b - b') ^ 2 := by
          rcases hne with ha | hb
          · by_cases hb0 : b - b' = 0
            · nlinarith [sq_pos_of_ne_zero ha, hb0]
            · nlinarith [sq_pos_of_ne_zero hb0, sq_nonneg (2 * (a - a') + (b - b'))]
          · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg (2 * (a - a') + (b - b'))]
        have hreal : (1 : ℝ) ≤ ((a : ℝ) - a') ^ 2 + ((a : ℝ) - a') * ((b : ℝ) - b') +
            ((b : ℝ) - b') ^ 2 := by exact_mod_cast hint
        have hsq : 4 ≤ dist (L a b) (L a' b') ^ 2 := by
          rw [hdist2]; simp only [L, Matrix.cons_val_zero, Matrix.cons_val_one]
          have h_id : (2 * (a : ℝ) + b - (2 * a' + b')) ^ 2 + (w * b - w * b') ^ 2 =
              4 * (((a : ℝ) - a') ^ 2 + ((a : ℝ) - a') * ((b : ℝ) - b') +
                ((b : ℝ) - b') ^ 2) := by
            linear_combination ((b : ℝ) - b') ^ 2 * hw2
          linarith
        nlinarith [dist_nonneg (x := L a b) (y := L a' b')]
      linarith [dist_triangle (L a b) x (L a' b'), dist_triangle x y (L a' b'),
        dist_comm (L a b) x]
  let Kq : Fin 12 → ℤ × ℤ :=
    ![(0, 0), (7, 0), (-7, 0), (0, 7), (0, -7),
      (5, 5), (-5, 5), (5, -5), (-5, -5),
      (16, 0), (24, 0), (32, 0)]
  let K : Fin 12 → ℝ² := fun i => !₂[(Kq i).1 / 8, (Kq i).2 / 8]
  have hK_inj : Function.Injective K := by
    have hKq : Function.Injective Kq := by decide
    intro i j hij
    have h0 : ((Kq i).1 : ℝ) / 8 = (Kq j).1 / 8 := by
      simpa [K] using congrArg (fun v : ℝ² => v 0) hij
    have h1 : ((Kq i).2 : ℝ) / 8 = (Kq j).2 / 8 := by
      simpa [K] using congrArg (fun v : ℝ² => v 1) hij
    have h0' : ((Kq i).1 : ℝ) = (Kq j).1 := by linarith
    have h1' : ((Kq i).2 : ℝ) = (Kq j).2 := by linarith
    exact hKq (Prod.ext (Int.cast_injective h0') (Int.cast_injective h1'))
  obtain ⟨p, hp, hcong⟩ := hH S hS K hK_inj
  have hd_eq : ∀ i j : Fin 12, dist (p i) (p j) ^ 2 = dist (K i) (K j) ^ 2 := fun i j => by
    rw [congruent_iff_dist_eq.mp hcong i j]
  let o : ℝ² := p 0
  let e₀ : ℝ² := (8 / 7 : ℝ) • (p 1 - p 0)
  let e₁ : ℝ² := (8 / 7 : ℝ) • (p 3 - p 0)
  have hK0 : K 0 0 = 0 ∧ K 0 1 = 0 := by simp [K, Kq]
  have hK1 : K 1 0 = 7 / 8 ∧ K 1 1 = 0 := by simp [K, Kq]
  have hK3 : K 3 0 = 0 ∧ K 3 1 = 7 / 8 := by simp [K, Kq]
  have he0 : e₀ 0 ^ 2 + e₀ 1 ^ 2 = 1 := by
    have h1 := hd_eq 1 0; rw [hdist2, hdist2, hK1.1, hK1.2, hK0.1, hK0.2] at h1
    simp only [e₀, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination (64 / 49 : ℝ) * h1
  have he1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h1 := hd_eq 3 0; rw [hdist2, hdist2, hK3.1, hK3.2, hK0.1, hK0.2] at h1
    simp only [e₁, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination (64 / 49 : ℝ) * h1
  have he01 : e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1 = 0 := by
    have h1 := hd_eq 1 3; rw [hdist2, hdist2, hK1.1, hK1.2, hK3.1, hK3.2] at h1
    simp only [e₀, e₁, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at he0 he1 ⊢
    linear_combination (1 / 2 : ℝ) * he0 + (1 / 2 : ℝ) * he1 - (32 / 49 : ℝ) * h1
  have hdot0 : ∀ idx : Fin 12,
      (p idx 0 - o 0) * e₀ 0 + (p idx 1 - o 1) * e₀ 1 = K idx 0 := fun idx => by
    have h1 := hd_eq idx 0; have h2 := hd_eq idx 1
    rw [hdist2, hdist2] at h1 h2
    rw [hK0.1, hK0.2] at h1; rw [hK1.1, hK1.2] at h2
    simp only [o, e₀, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at he0 ⊢
    linear_combination (4 / 7 : ℝ) * (h1 - h2) + (7 / 16 : ℝ) * he0
  have hdot1 : ∀ idx : Fin 12,
      (p idx 0 - o 0) * e₁ 0 + (p idx 1 - o 1) * e₁ 1 = K idx 1 := fun idx => by
    have h1 := hd_eq idx 0; have h2 := hd_eq idx 3
    rw [hdist2, hdist2] at h1 h2
    rw [hK0.1, hK0.2] at h1; rw [hK3.1, hK3.2] at h2
    simp only [o, e₁, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at he1 ⊢
    linear_combination (4 / 7 : ℝ) * (h1 - h2) + (7 / 16 : ℝ) * he1
  have hlat : ∃ a b : ℤ, dist o (L a b) ^ 2 ≤ 4 / 3 := by
    obtain ⟨a, b, hab⟩ := hex_lattice_cover o
    refine ⟨a, b, ?_⟩
    rw [hdist2]; simpa only [L, w, Matrix.cons_val_zero, Matrix.cons_val_one] using hab
  obtain ⟨a, b, hab⟩ := hlat
  let q : ℝ² := L a b
  let u : ℝ := (q 0 - o 0) * e₀ 0 + (q 1 - o 1) * e₀ 1
  let v : ℝ := (q 0 - o 0) * e₁ 0 + (q 1 - o 1) * e₁ 1
  have huv : u ^ 2 + v ^ 2 ≤ 4 / 3 := by
    have h1 := orth_norm_sq_juhasz (v := q - o) he0 he1 he01
    rw [hdist2] at hab
    simp only [u, v, q, PiLp.sub_apply] at h1 ⊢
    linarith
  have hcover : ∃ idx : Fin 12, (K idx 0 - u) ^ 2 + (K idx 1 - v) ^ 2 < 1 / 4 := by
    have hsym : ∀ {x y : ℝ}, 0 ≤ y → y ≤ x → x ^ 2 + y ^ 2 ≤ 4 / 3 →
        x ^ 2 + y ^ 2 < 1 / 4 ∨ (x - 7 / 8) ^ 2 + y ^ 2 < 1 / 4 ∨
          (x - 5 / 8) ^ 2 + (y - 5 / 8) ^ 2 < 1 / 4 :=
      fun hy hxy hR => nine_point_cover_pos hy hxy hR
    by_cases hswap : |v| ≤ |u|
    · rcases hsym (abs_nonneg v) hswap (by simpa [sq_abs] using huv) with h | h | h
      · exact ⟨0, by simp [K, Kq]; linarith [sq_abs u, sq_abs v]⟩
      · by_cases hu : 0 ≤ u
        · exact ⟨1, by simp [K, Kq]; rw [abs_of_nonneg hu] at h; linarith [sq_abs v]⟩
        · exact ⟨2, by simp [K, Kq]; rw [abs_of_neg (not_le.mp hu)] at h; linarith [sq_abs v]⟩
      · by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
        · exact ⟨5, by simp [K, Kq]; rw [abs_of_nonneg hu, abs_of_nonneg hv] at h; linarith⟩
        · exact ⟨7, by
            simp [K, Kq]; rw [abs_of_nonneg hu, abs_of_neg (not_le.mp hv)] at h; linarith⟩
        · exact ⟨6, by
            simp [K, Kq]; rw [abs_of_neg (not_le.mp hu), abs_of_nonneg hv] at h; linarith⟩
        · exact ⟨8, by
            simp [K, Kq]
            rw [abs_of_neg (not_le.mp hu), abs_of_neg (not_le.mp hv)] at h; linarith⟩
    · push Not at hswap
      rcases hsym (abs_nonneg u) hswap.le (by simpa [sq_abs, add_comm] using huv) with h | h | h
      · exact ⟨0, by simp [K, Kq]; linarith [sq_abs u, sq_abs v]⟩
      · by_cases hv : 0 ≤ v
        · exact ⟨3, by simp [K, Kq]; rw [abs_of_nonneg hv] at h; linarith [sq_abs u]⟩
        · exact ⟨4, by simp [K, Kq]; rw [abs_of_neg (not_le.mp hv)] at h; linarith [sq_abs u]⟩
      · by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
        · exact ⟨5, by simp [K, Kq]; rw [abs_of_nonneg hu, abs_of_nonneg hv] at h; linarith⟩
        · exact ⟨7, by
            simp [K, Kq]; rw [abs_of_nonneg hu, abs_of_neg (not_le.mp hv)] at h; linarith⟩
        · exact ⟨6, by
            simp [K, Kq]; rw [abs_of_neg (not_le.mp hu), abs_of_nonneg hv] at h; linarith⟩
        · exact ⟨8, by
            simp [K, Kq]
            rw [abs_of_neg (not_le.mp hu), abs_of_neg (not_le.mp hv)] at h; linarith⟩
  obtain ⟨idx, hidx⟩ := hcover
  have hpq : dist (p idx) q ^ 2 < 1 / 4 := by
    have h1 := orth_norm_sq_juhasz (v := p idx - q) he0 he1 he01
    have h2 : (p idx - q) 0 * e₀ 0 + (p idx - q) 1 * e₀ 1 = K idx 0 - u := by
      have := hdot0 idx; simp only [u, PiLp.sub_apply]; linarith
    have h3 : (p idx - q) 0 * e₁ 0 + (p idx - q) 1 * e₁ 1 = K idx 1 - v := by
      have := hdot1 idx; simp only [v, PiLp.sub_apply]; linarith
    rw [h2, h3] at h1
    rw [hdist2]
    simp only [PiLp.sub_apply] at h1
    linarith
  have hmem : p idx ∈ S := ⟨a, b, by
    have : dist (p idx) q ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith
    nlinarith [dist_nonneg (x := p idx) (y := q)]⟩
  exact hp idx hmem

end Erdos214
