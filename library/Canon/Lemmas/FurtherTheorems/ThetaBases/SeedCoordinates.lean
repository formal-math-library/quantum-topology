/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.PrincipalData
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TropicalRun
import Canon.FurtherTheorems.ThetaBases.ClusterComplex

/-!
# Coordinates of real tropical points

The coordinates of a real tropical point in the seeds reached by mutations depend on the point in a
positively homogeneous way, and those of the integral points are the library's tropical mutations.

## Main statements

* `FurtherTheorems.ThetaBases.seedCoordinates_append`: the mutations of two lists;
* `FurtherTheorems.ThetaBases.seedCoordinates_smul`: homogeneity;
* `FurtherTheorems.ThetaBases.seedCoordinates_cons_cons`: two mutations at one index;
* `FurtherTheorems.ThetaBases.seedCoordinates_dualBasisPoint`: the integral points.
-/

namespace FurtherTheorems.ThetaBases

open Cluster GarsideBaxter.DonaldsonThomas

variable {J : Type*} [DecidableEq J]

/-- The mutations of two lists. -/
theorem seedCoordinates_append (ε : Matrix J J ℤ) (ks ls : List J) (x : J → ℝ) :
    seedCoordinates ε (ks ++ ls) x =
      seedCoordinates (ks.foldl (matrixMutation id) ε) ls (seedCoordinates ε ks x) := by
  induction ks generalizing ε x with
  | nil => rfl
  | cons k ks ih => exact ih _ _

/-- The coordinates are positively homogeneous functions of the point. -/
theorem seedCoordinates_smul (ε : Matrix J J ℤ) (ks : List J) {c : ℝ} (hc : 0 ≤ c) (x : J → ℝ) :
    seedCoordinates ε ks (c • x) = c • seedCoordinates ε ks x := by
  induction ks generalizing ε x with
  | nil => rfl
  | cons k ks ih =>
    rw [seedCoordinates, seedCoordinates, ← ih]
    congr 1
    funext i
    have h : max (c * x k) 0 = c * max (x k) 0 := by rw [mul_max_of_nonneg _ _ hc, mul_zero]
    simp only [Pi.smul_apply, smul_eq_mul, h]
    split_ifs <;> ring

/-- The mutation at the same index in the mutated seed leads back to the first coordinates. -/
theorem seedCoordinates_cons_cons (ε : Matrix J J ℤ) (k : J) (ks : List J) (x : J → ℝ) :
    seedCoordinates ε (k :: k :: ks) x = seedCoordinates ε ks x := by
  rw [seedCoordinates, seedCoordinates, matrixMutation_matrixMutation]
  congr 1
  funext i
  by_cases hi : i = k
  · simp [hi]
  · have h1 : ((max (ε i k) 0 : ℤ) : ℝ) - ((max (-ε i k) 0 : ℤ) : ℝ) = ε i k := by
      exact_mod_cast max_zero_sub_max_neg_zero (ε i k)
    have h2 : max (x k) 0 - max (-x k) 0 = x k := by
      rcases le_total 0 (x k) with h | h <;> simp [h]
    simp only [hi, if_false, if_true, matrixMutation_of_eq id ε k i k (.inr rfl), Int.cast_neg]
    linear_combination x k * h1 - ε i k * h2

variable {ex : Finset J} {d : J → ℕ+}

/-- A mutation at an exchangeable index keeps the multipliers of a matrix. -/
theorem mul_matrixMutation_eq_neg {ε : Matrix J J ℤ}
    (hε : ∀ i, ∀ j ∈ ex, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)) {k : J} (hk : k ∈ ex)
    (i : J) {j : J} (hj : j ∈ ex) : ((d i : ℕ) : ℤ) * matrixMutation id ε k i j =
      -(((d j : ℕ) : ℤ) * matrixMutation id ε k j i) := by
  by_cases h : i = k ∨ j = k
  · rw [matrixMutation_of_eq id ε k i j h, matrixMutation_of_eq id ε k j i h.symm]
    linear_combination -hε i j hj
  · rw [not_or] at h
    rw [matrixMutation_of_ne id ε k i j h.1 h.2, matrixMutation_of_ne id ε k j i h.2 h.1]
    have hc : ((d j : ℕ) : ℤ) * max (ε j k) 0 = ((d k : ℕ) : ℤ) * max (-ε k j) 0 := by
      rw [mul_max_of_nonneg _ _ (Int.natCast_nonneg _),
        mul_max_of_nonneg _ _ (Int.natCast_nonneg _), hε j k hk, mul_zero, mul_zero, mul_neg]
    have he : ((d k : ℕ) : ℤ) * max (-ε k i) 0 = ((d i : ℕ) : ℤ) * max (ε i k) 0 := by
      rw [mul_max_of_nonneg _ _ (Int.natCast_nonneg _),
        mul_max_of_nonneg _ _ (Int.natCast_nonneg _), hε i k hk, mul_zero, mul_zero, mul_neg]
    simp only [id]
    linear_combination hε i j hj + ε k i * hc + max (-ε k j) 0 * hε i k hk +
      max (-ε k i) 0 * hε j k hk - ε k j * he

/-- A mutation of an integral point. -/
theorem dualBasisPoint_tropicalXMutation [Fintype J] {ε : Matrix J J ℤ} {k : J}
    (hε : ∀ i, ((d i : ℕ) : ℤ) * ε i k = -(((d k : ℕ) : ℤ) * ε k i)) (q : J → ℤ) {i : J}
    (hi : i ≠ k) : dualBasisPoint d (tropicalXMutation ε.transpose k q) i = dualBasisPoint d q i +
      max (ε i k) 0 * dualBasisPoint d q k - ε i k * max (dualBasisPoint d q k) 0 := by
  have hL : ∀ i, ((d i : ℕ) : ℤ) * ((multiplierLcm d / d i : ℕ) : ℤ) = (multiplierLcm d : ℤ) :=
    fun i => by exact_mod_cast Nat.mul_div_cancel' (coe_dvd_multiplierLcm d i)
  have hLε : ((multiplierLcm d / d i : ℕ) : ℤ) * ε k i =
      ((multiplierLcm d / d k : ℕ) : ℤ) * -ε i k := by
    refine mul_left_cancel₀ (Int.natCast_ne_zero.2 (multiplierLcm_ne_zero d)) ?_
    linear_combination
      ((multiplierLcm d / d i : ℕ) : ℤ) * ((multiplierLcm d / d k : ℕ) : ℤ) * hε i -
        ((multiplierLcm d / d i : ℕ) : ℤ) * ε k i * hL k -
          ((multiplierLcm d / d k : ℕ) : ℤ) * ε i k * hL i
  have hpos : ∀ s : ℤ, ((multiplierLcm d / d i : ℕ) : ℤ) * max (s * ε k i) 0 =
      ((multiplierLcm d / d k : ℕ) : ℤ) * max (-(s * ε i k)) 0 := fun s => by
    rw [mul_max_of_nonneg _ _ (Int.natCast_nonneg _),
      mul_max_of_nonneg _ _ (Int.natCast_nonneg _), mul_left_comm, hLε, mul_zero, mul_zero]
    ring_nf
  have hk := max_zero_sub_max_neg_zero (ε i k)
  simp only [dualBasisPoint]
  rcases le_total 0 (q k) with h | h
  · rw [tropicalXMutation_eq _ _ _ hi (.inl rfl) (by simpa using h),
      max_eq_left (mul_nonneg (Int.natCast_nonneg _) h), Matrix.transpose_apply]
    have := hpos 1
    simp only [one_mul] at this ⊢
    linear_combination q k * this - ((multiplierLcm d / d k : ℕ) : ℤ) * q k * hk
  · rw [tropicalXMutation_eq _ _ _ hi (.inr rfl) (by simpa using h),
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h),
      Matrix.transpose_apply]
    have := hpos (-1)
    simp only [neg_mul, one_mul, neg_neg] at this ⊢
    linear_combination q k * this

/-- **The integral points** of `M°_ℝ` have the coordinates of the library's tropical mutations. -/
theorem seedCoordinates_dualBasisPoint [Fintype J] (ks : List ex) : ∀ {ε : Matrix J J ℤ},
    (∀ i, ∀ j ∈ ex, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)) → ∀ q : J → ℤ,
      seedCoordinates ε (ks.map Subtype.val) (fun i => (dualBasisPoint d q i : ℝ)) =
        fun i => (dualBasisPoint d (tropicalXRun ε.transpose (ks.map Subtype.val) q) i : ℝ) := by
  induction ks with
  | nil => exact fun _ _ => rfl
  | cons k ks ih =>
    intro ε hε q
    have hT : matrixMutation id ε.transpose k = (matrixMutation id ε k).transpose := by
      ext i j
      simp only [matrixMutation, Matrix.of_apply, Matrix.transpose_apply, id]
      refine if_congr or_comm rfl ?_
      rw [mul_comm |ε k i|, mul_comm (ε k i), add_comm (_ * |ε k i|)]
    rw [List.map_cons, seedCoordinates, tropicalXRun, hT,
      ← ih (fun i j hj => mul_matrixMutation_eq_neg hε k.2 i hj)]
    congr 1
    funext i
    by_cases hi : i = k
    · simp [hi, dualBasisPoint, tropicalXMutation]
    · rw [if_neg hi, dualBasisPoint_tropicalXMutation (fun i => hε i k k.2) q hi]
      push_cast
      ring

end FurtherTheorems.ThetaBases
