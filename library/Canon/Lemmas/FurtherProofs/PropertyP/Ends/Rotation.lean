/-
Two-forms in dimension four under a rotation of the frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Two-forms under rotations

A rotation of the frame of a four-dimensional space carries anti-self-dual forms to anti-self-dual
forms and preserves the sum of the squares of the components.

## Main definitions

* `FurtherProofs.PropertyP.rotated R F`: the components of a two-form in the turned frame.

## Main results

* `FurtherProofs.PropertyP.selfDual_rotated`: anti-self-dual forms.
* `FurtherProofs.PropertyP.sum_norm_rotated_sq`: the norm.
-/

open scoped Matrix

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Matrix (Fin 4) (Fin 4) ℝ}

/-- The components of the two-form `F` in the frame with the rows of `R`. -/
def rotated {V : Type*} [AddCommGroup V] [Module ℝ V] (R : Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 4 → Fin 4 → V) (i j : Fin 4) : V :=
  ∑ k, ∑ l, (R i k * R j l) • F k l

/-- The last row of a rotation is the cross product of the others. -/
theorem last_row_eq (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (i : Fin 4) :
    R 3 i = (R.updateRow 3 (Pi.single i 1)).det := by
  obtain ⟨h1, h2⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 hR
  have h3 : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 h1
  have h4 : R.adjugate = Rᵀ := by
    calc R.adjugate = R.adjugate * (R * Rᵀ) := by rw [h3, mul_one]
      _ = Rᵀ := by rw [← mul_assoc, Matrix.adjugate_mul, h2, one_smul, one_mul]
  have h5 := congrFun (congrFun h4 i) 3
  rw [Matrix.adjugate_apply] at h5
  exact h5.symm

/-- The minor of the vectors `a` and `b` in the columns `k` and `l`. -/
def minor (a b : Fin 4 → ℝ) (k l : Fin 4) : ℝ :=
  a k * b l - a l * b k

/-- Minors are antisymmetric. -/
theorem minor_swap (a b : Fin 4 → ℝ) (k l : Fin 4) : minor a b k l = -minor b a k l := by
  unfold minor
  ring

/-- The vector `d` is the cross product of the vectors `a`, `b` and `c`. -/
def IsCross (a b c d : Fin 4 → ℝ) : Prop :=
  d 0 = -(a 1 * minor b c 2 3 + a 2 * minor b c 3 1 + a 3 * minor b c 1 2) ∧
    d 1 = a 0 * minor b c 2 3 + a 2 * minor b c 3 0 + a 3 * minor b c 0 2 ∧
    d 2 = a 0 * minor b c 3 1 + a 1 * minor b c 0 3 + a 3 * minor b c 1 0 ∧
    d 3 = a 0 * minor b c 1 2 + a 1 * minor b c 2 0 + a 2 * minor b c 0 1

/-- The cross product does not change under cyclic permutations. -/
theorem IsCross.rotate {a b c d : Fin 4 → ℝ} (h : IsCross a b c d) : IsCross b c a d := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  unfold minor at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold minor <;> linarith

/-- **Complementary minors of an oriented orthonormal frame agree.** -/
theorem IsCross.minor_eq {a b c d : Fin 4 → ℝ} (h : IsCross a b c d) (hc : ∑ k, c k * c k = 1)
    (ha : ∑ k, a k * c k = 0) (hb : ∑ k, b k * c k = 0) :
    minor c d 2 3 = minor a b 0 1 ∧ minor c d 0 1 = minor a b 2 3 ∧
      minor c d 3 1 = minor a b 0 2 ∧ minor c d 0 2 = minor a b 3 1 ∧
      minor c d 1 2 = minor a b 0 3 ∧ minor c d 0 3 = minor a b 1 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [Fin.sum_univ_four] at hc ha hb
  have key : ∀ p q, a p * b q - a q * b p = (a p * b q - a q * b p) *
      (c 0 * c 0 + c 1 * c 1 + c 2 * c 2 + c 3 * c 3) +
      (c p * a q - c q * a p) * (b 0 * c 0 + b 1 * c 1 + b 2 * c 2 + b 3 * c 3) +
      (c q * b p - c p * b q) * (a 0 * c 0 + a 1 * c 1 + a 2 * c 2 + a 3 * c 3) := fun p q => by
    rw [ha, hb, hc]
    ring
  unfold minor at h0 h1 h2 h3 ⊢
  rw [h0, h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [key 0 1]; ring
  · rw [key 2 3]; ring
  · rw [key 0 2]; ring
  · rw [key 3 1]; ring
  · rw [key 0 3]; ring
  · rw [key 1 2]; ring

/-- **Rotations carry anti-self-dual forms to anti-self-dual forms.** -/
theorem selfDual_rotated {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) {F : Fin 4 → Fin 4 → V}
    (hF : ∀ i j, F i j = -F j i) (h : ∀ i, selfDual F i = 0) (i : Fin 3) :
    selfDual (rotated R F) i = 0 := by
  have h3 : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1
  have r : ∀ a b, ∑ k, R a k * R b k = (1 : Matrix (Fin 4) (Fin 4) ℝ) a b := fun a b => by
    rw [← h3, Matrix.mul_apply]
    rfl
  have hc : IsCross (R 0) (R 1) (R 2) (R 3) := by
    unfold IsCross minor
    rw [last_row_eq hR 0, last_row_eq hR 1, last_row_eq hR 2, last_row_eq hR 3]
    simp only [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.updateRow_apply, Fin.succAbove]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  -- an anti-self-dual form has three components
  have f0 : ∀ k, F k k = 0 := fun k => by
    have h4 : (2 : ℝ) • F k k = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 (hF k k)
    exact (smul_eq_zero_iff_right two_ne_zero).1 h4
  have f1 : F 2 3 = -F 0 1 := eq_neg_of_add_eq_zero_right (h 0)
  have f2 : F 3 1 = -F 0 2 := eq_neg_of_add_eq_zero_right (h 1)
  have f3 : F 1 2 = -F 0 3 := eq_neg_of_add_eq_zero_right (h 2)
  have hrot : ∀ a b, rotated R F a b = (minor (R a) (R b) 0 1 - minor (R a) (R b) 2 3) • F 0 1 +
      (minor (R a) (R b) 0 2 - minor (R a) (R b) 3 1) • F 0 2 +
      (minor (R a) (R b) 0 3 - minor (R a) (R b) 1 2) • F 0 3 := fun a b => by
    simp only [rotated, Fin.sum_univ_four, f0, hF 1 0, hF 2 0, hF 3 0, hF 2 1, hF 1 3, hF 3 2, f1,
      f2, f3, minor]
    module
  have hi : ∀ a b c d, minor (R c) (R d) 2 3 = minor (R a) (R b) 0 1 ∧
      minor (R c) (R d) 0 1 = minor (R a) (R b) 2 3 ∧
      minor (R c) (R d) 3 1 = minor (R a) (R b) 0 2 ∧
      minor (R c) (R d) 0 2 = minor (R a) (R b) 3 1 ∧
      minor (R c) (R d) 1 2 = minor (R a) (R b) 0 3 ∧
      minor (R c) (R d) 0 3 = minor (R a) (R b) 1 2 → rotated R F a b + rotated R F c d = 0 := by
    rintro a b c d ⟨h1, h2, h3, h4, h5, h6⟩
    rw [hrot, hrot, h1, h2, h3, h4, h5, h6]
    module
  fin_cases i
  · exact hi 0 1 2 3 (hc.minor_eq (r 2 2) (r 0 2) (r 1 2))
  · obtain ⟨h1, h2, h4, h5, h6, h7⟩ := hc.rotate.rotate.minor_eq (r 1 1) (r 2 1) (r 0 1)
    refine hi 0 2 3 1 ?_
    rw [minor_swap (R 3), minor_swap (R 0)]
    simp only [minor_swap (R 3) (R 1), minor_swap (R 0) (R 2), h1, h2, h4, h5, h6, h7, and_self]
  · obtain ⟨h1, h2, h4, h5, h6, h7⟩ := hc.rotate.minor_eq (r 0 0) (r 1 0) (r 2 0)
    exact hi 0 3 1 2 ⟨h2.symm, h1.symm, h5.symm, h4.symm, h7.symm, h6.symm⟩

/-- Orthogonal matrices preserve the sum of the squares of the norms. -/
theorem sum_norm_sum_smul_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hR : R ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (v : Fin 4 → V) :
    ∑ i, ‖∑ k, R i k • v k‖ ^ 2 = ∑ k, ‖v k‖ ^ 2 := by
  have h3 : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 hR
  have r : ∀ k l, ∑ i, R i k * R i l = (1 : Matrix (Fin 4) (Fin 4) ℝ) k l := fun k l => by
    rw [← h3, Matrix.mul_apply]
    rfl
  have h1 : ∀ i, ‖∑ k, R i k • v k‖ ^ 2 = ∑ k, ∑ l, R i k * R i l * inner ℝ (v k) (v l) :=
    fun i => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_smul_left, inner_smul_right, ← mul_assoc]
    rfl
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, r, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, real_inner_self_eq_norm_sq]

/-- **Rotations preserve the norm of two-forms.** -/
theorem sum_norm_rotated_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hR : R ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (F : Fin 4 → Fin 4 → V) :
    ∑ i, ∑ j, ‖rotated R F i j‖ ^ 2 = ∑ i, ∑ j, ‖F i j‖ ^ 2 := by
  have h1 : ∀ i j, rotated R F i j = ∑ l, R j l • ∑ k, R i k • F k l := fun i j => by
    rw [rotated, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]
  simp only [h1, sum_norm_sum_smul_sq hR]
  rw [Finset.sum_comm]
  simp only [sum_norm_sum_smul_sq hR]
  exact Finset.sum_comm

end FurtherProofs.PropertyP
