/-
Centred and normalised tuples of vectors.
-/
import Canon.Jacobi.KnotCompactification
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Directions of tuples

The differences of a tuple with its barycentre, scaled to unit total square, in any inner product
space.  They only depend on the differences of the points up to a positive factor, and are smooth
where the points are not all equal.

## Main definitions

* `Jacobi.Compactification.direction`: the normalised tuple; in `ℝ⁴` it is
  `Jacobi.diagonalDirection`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped ContDiff Classical

noncomputable section

namespace Jacobi.Compactification

variable {ι : Type*} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {A : Finset ι}
  {x y : ι → F} {i j : ι}

/-- The difference with the barycentre of `A`. -/
def centred (A : Finset ι) (x : ι → F) (i : ι) : F := x i - (A.card : ℝ)⁻¹ • ∑ l ∈ A, x l

/-- The root of the sum of the squares of the differences with the barycentre. -/
def spread (A : Finset ι) (x : ι → F) : ℝ := Real.sqrt (∑ j ∈ A, ‖centred A x j‖ ^ 2)

/-- The differences with the barycentre of `A`, scaled to unit total square. -/
def direction (A : Finset ι) (x : ι → F) : ι → F := fun i =>
  if i ∈ A then (spread A x)⁻¹ • centred A x i else 0

/-- In `ℝ⁴` this is the blow-up coordinate of the compactification. -/
theorem diagonalDirection_eq (A : Finset ι) (p : ι → EuclideanSpace ℝ (Fin 4)) :
    Jacobi.diagonalDirection A p = direction A p := by
  funext i
  simp only [Jacobi.diagonalDirection, direction, spread, centred]

theorem centred_sub_centred (A : Finset ι) (x : ι → F) (i j : ι) :
    centred A x i - centred A x j = x i - x j := by
  simp [centred]

theorem centred_eq_sum_sub (hA : A.Nonempty) (x : ι → F) (i : ι) :
    centred A x i = (A.card : ℝ)⁻¹ • ∑ l ∈ A, (x i - x l) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hA.card_ne_zero)]
  rfl

theorem sum_centred (A : Finset ι) (x : ι → F) : ∑ i ∈ A, centred A x i = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  simp only [centred, Finset.sum_sub_distrib, Finset.sum_const]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hA.card_ne_zero), sub_self]

theorem spread_pos (h : ∃ i ∈ A, ∃ j ∈ A, x i ≠ x j) : 0 < spread A x := by
  obtain ⟨i, hi, j, hj, hij⟩ := h
  refine Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) fun h0 => ?_)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0.symm
  have hc : ∀ l ∈ A, centred A x l = 0 := fun l hl =>
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hz l hl))
  refine hij (sub_eq_zero.1 ?_)
  rw [← centred_sub_centred A, hc i hi, hc j hj, sub_zero]

theorem direction_sub (hi : i ∈ A) (hj : j ∈ A) :
    direction A x i - direction A x j = (spread A x)⁻¹ • (x i - x j) := by
  simp only [direction, if_pos hi, if_pos hj, ← smul_sub, centred_sub_centred]

/-- The direction only depends on the differences up to a positive factor. -/
theorem direction_eq_of_sub {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ A, ∀ j ∈ A, y i - y j = r • (x i - x j)) : direction A y = direction A x := by
  funext i
  by_cases hi : i ∈ A
  · have hc : ∀ l ∈ A, centred A y l = r • centred A x l := fun l hl => by
      rw [centred_eq_sum_sub ⟨i, hi⟩, centred_eq_sum_sub ⟨i, hi⟩,
        Finset.sum_congr rfl fun m hm => h l hl m hm, ← Finset.smul_sum, smul_comm]
    have hs : spread A y = r * spread A x := by
      rw [spread, spread, Finset.sum_congr rfl fun l hl => by
        rw [hc l hl, norm_smul, Real.norm_of_nonneg hr.le, mul_pow], ← Finset.mul_sum,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    simp only [direction, if_pos hi, hs, hc i hi, smul_smul]
    rw [mul_inv, mul_comm r⁻¹, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  · simp only [direction, if_neg hi]

theorem direction_congr (h : ∀ i ∈ A, y i = x i) : direction A y = direction A x :=
  direction_eq_of_sub one_pos fun i hi j hj => by rw [h i hi, h j hj, one_smul]

theorem direction_of_not_mem (x : ι → F) (hi : i ∉ A) : direction A x i = 0 := if_neg hi

theorem direction_of_card_le_one (hA : A.card ≤ 1) (x : ι → F) : direction A x = 0 := by
  funext i
  by_cases hi : i ∈ A
  · have : A = {i} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, fun l hl => Finset.card_le_one.1 hA l hl i hi⟩
    subst this
    simp [direction, centred]
  · exact if_neg hi

theorem direction_ne (h : ∃ i ∈ A, ∃ j ∈ A, x i ≠ x j) :
    ∃ i ∈ A, ∃ j ∈ A, direction A x i ≠ direction A x j := by
  have hs := spread_pos h
  obtain ⟨i, hi, j, hj, hij⟩ := h
  refine ⟨i, hi, j, hj, fun e => hij ?_⟩
  have h0 := direction_sub (x := x) hi hj
  rw [e, sub_self, eq_comm, smul_eq_zero, inv_eq_zero, sub_eq_zero] at h0
  exact h0.resolve_left hs.ne'

/-- A tuple with zero sum and unit total square. -/
def IsNormalised (A : Finset ι) (d : ι → F) : Prop :=
  ∑ i ∈ A, d i = 0 ∧ ∑ i ∈ A, ‖d i‖ ^ 2 = 1

theorem isNormalised_direction (h : ∃ i ∈ A, ∃ j ∈ A, x i ≠ x j) :
    IsNormalised A (direction A x) := by
  have hs := spread_pos h
  constructor
  · rw [Finset.sum_congr rfl fun i hi => show direction A x i = _ from if_pos hi,
      ← Finset.smul_sum, sum_centred, smul_zero]
  · rw [Finset.sum_congr rfl fun i hi => by
        rw [direction, if_pos hi, norm_smul, mul_pow],
      ← Finset.mul_sum, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
      ← Real.sq_sqrt (Finset.sum_nonneg fun l _ => sq_nonneg ‖centred A x l‖), ← mul_pow,
      ← spread, inv_mul_cancel₀ hs.ne', one_pow]

theorem IsNormalised.exists_ne {d : ι → F} (h : IsNormalised A d) :
    ∃ i ∈ A, ∃ j ∈ A, d i ≠ d j := by
  by_contra! hc
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using h.2
  have h0 : d a = 0 := by
    have h1 := h.1
    rw [Finset.sum_congr rfl fun i hi => hc i hi a ha, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at h1
    exact h1.resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem ha))
  simpa [Finset.sum_congr rfl fun i hi => show ‖d i‖ ^ 2 = 0 by rw [hc i hi a ha, h0]; simp]
    using h.2

omit [InnerProductSpace ℝ F] in
theorem isClosed_isNormalised [Fintype ι] (A : Finset ι) :
    IsClosed {d : ι → F | IsNormalised A d} :=
  (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm.pow 2))
      continuous_const)

theorem contDiff_centred [Fintype ι] (A : Finset ι) (i : ι) :
    ContDiff ℝ ∞ fun x : ι → F => centred A x i :=
  (contDiff_apply ℝ F i).sub
    ((ContDiff.sum fun l _ => contDiff_apply ℝ F l).const_smul _)

/-- The direction is smooth where the points are not all equal. -/
theorem contDiffAt_direction [Fintype ι] (h : ∃ i ∈ A, ∃ j ∈ A, x i ≠ x j) :
    ContDiffAt ℝ ∞ (fun x : ι → F => direction A x) x := by
  refine contDiffAt_pi.2 fun i => ?_
  by_cases hi : i ∈ A
  · simp only [direction, if_pos hi]
    have hsum : ContDiff ℝ ∞ fun x : ι → F => ∑ l ∈ A, ‖centred A x l‖ ^ 2 :=
      ContDiff.sum fun l _ => (contDiff_centred A l).norm_sq ℝ
    have hs := spread_pos h
    exact ((hsum.contDiffAt.sqrt (Real.sqrt_pos.1 hs).ne').inv hs.ne').smul
      (contDiff_centred A i).contDiffAt
  · simp only [direction, if_neg hi]
    exact contDiffAt_const

end Jacobi.Compactification
