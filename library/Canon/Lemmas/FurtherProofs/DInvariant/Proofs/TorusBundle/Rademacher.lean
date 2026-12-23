import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NumberTheory.DedekindInverse
import Canon.NumberTheory.ModularForms.RademacherPsi
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.Modular

/-!
# Rademacher's functions on `SL(2, ℤ)`

For `A = (a b; c d)` the function `Matrix.SpecialLinearGroup.rademacherPhi` is `Φ A = b / d`
when `c = 0` and `Φ A = (a + d) / c - 12 sign c s(d, |c|)` otherwise; the function
`Matrix.SpecialLinearGroup.rademacherPsi` is `Ψ A = Φ A - 3 sign (c (a + d))`.  By Dedekind
reciprocity `Φ (T ^ n A) = Φ A + n` and `Φ (S A) = Φ A - 3 sign (a c)`; so both are integers,
both change sign under inversion, and `Ψ` is invariant under conjugation.
-/

open Matrix

open Matrix.SpecialLinearGroup (rademacherPhi rademacherPsi)

open scoped MatrixGroups

namespace FurtherProofs.DInvariant.TorusBundle

/-- `Φ` in terms of the four entries when the lower left one is not zero, with `s(d, |c|)`
written as the sum of the first argument `sign c * a`. -/
theorem rademacherPhi_eq {A : SL(2, ℤ)} (hc : A 1 0 ≠ 0) :
    rademacherPhi A = ((A 0 0 : ℚ) + A 1 1) / A 1 0 -
      12 * dedekindSum ((A 1 0).sign * A 0 0) (A 1 0).natAbs := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  have h1 : dedekindSum (A 1 1) (A 1 0).natAbs = dedekindSum (A 0 0) (A 1 0).natAbs :=
    dedekindSum_eq_of_mul_modEq_one (Int.ModEq.symm (Int.modEq_iff_dvd.2 (by
      rw [Int.natAbs_dvd]
      exact ⟨A 0 1, by linear_combination hd⟩)))
  rw [rademacherPhi, if_neg hc, h1]
  rcases lt_or_gt_of_ne hc with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, neg_one_mul, dedekindSum_neg]
    simp
  · simp [Int.sign_eq_one_of_pos h]

/-- The shear `T ^ n` on the left adds `n` to `Φ`. -/
theorem rademacherPhi_T_zpow_mul (n : ℤ) (A : SL(2, ℤ)) :
    rademacherPhi (ModularGroup.T ^ n * A) = rademacherPhi A + n := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  have e : ∀ i, (ModularGroup.T ^ n * A) 0 i = A 0 i + n * A 1 i ∧
      (ModularGroup.T ^ n * A) 1 i = A 1 i := fun i => by
    simp only [SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, mul_apply, Fin.sum_univ_two]
    simp
  simp only [rademacherPhi, (e 0).1, (e 0).2, (e 1).1, (e 1).2]
  split_ifs with hc
  · have h1 : A 1 1 ≠ 0 := fun h => by simp [h, hc] at hd
    push_cast
    field_simp
  · push_cast
    field_simp
    ring

/-- The rotation `S` on the left takes `3 sign (a c)` from `Φ`. -/
theorem rademacherPhi_S_mul (A : SL(2, ℤ)) :
    rademacherPhi (ModularGroup.S * A) = rademacherPhi A - 3 * ((A 0 0 * A 1 0).sign : ℚ) := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  have e : ∀ i, (ModularGroup.S * A) 0 i = -A 1 i ∧ (ModularGroup.S * A) 1 i = A 0 i := fun i => by
    simp [mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
  by_cases hc : A 1 0 = 0
  · rw [hc, mul_zero] at hd ⊢
    have hu : A 0 0 = 1 ∧ A 1 1 = 1 ∨ A 0 0 = -1 ∧ A 1 1 = -1 := by
      rw [sub_zero] at hd
      exact Int.eq_one_or_neg_one_of_mul_eq_one' hd
    simp only [rademacherPhi, (e 0).1, (e 0).2, (e 1).1, (e 1).2, hc]
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, dedekindSum]
  by_cases ha : A 0 0 = 0
  · simp only [rademacherPhi, (e 0).1, (e 0).2, (e 1).1, (e 1).2, ha, if_neg hc]
    rw [ha, zero_mul, zero_sub] at hd
    have hu : A 0 1 = -1 ∧ A 1 0 = 1 ∨ A 0 1 = 1 ∧ A 1 0 = -1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' (show -A 0 1 * A 1 0 = 1 by linarith) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr ⟨by omega, h2⟩
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, dedekindSum, div_neg]
  have h2 : dedekindSum (A 0 1) (A 0 0).natAbs = -dedekindSum (A 1 0) (A 0 0).natAbs := by
    refine dedekindSum_eq_neg_of_mul_modEq_neg_one (Int.modEq_iff_dvd.2 ?_)
    rw [Int.natAbs_dvd]
    exact ⟨-A 1 1, by linear_combination hd⟩
  have h3 := dedekindSum_sign_reciprocity ha hc
    ⟨A 1 1, -A 0 1, by linear_combination hd⟩
  rw [rademacherPhi_eq hc, rademacherPhi, (e 0).1, (e 1).2, (e 0).2, if_neg ha, h2]
  have h4 : dedekindSum ((A 0 0).sign * A 1 0) (A 0 0).natAbs =
      ((A 0 0).sign : ℚ) * dedekindSum (A 1 0) (A 0 0).natAbs := by
    rcases lt_or_gt_of_ne ha with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, neg_one_mul, dedekindSum_neg]
      simp
    · simp [Int.sign_eq_one_of_pos h]
  rw [h4] at h3
  have ha' : (A 0 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have hc' : (A 1 0 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have hd' : (A 0 0 : ℚ) * A 1 1 - A 0 1 * A 1 0 = 1 := by exact_mod_cast hd
  push_cast at h3 ⊢
  field_simp at h3 ⊢
  linear_combination h3 - hd'

/-- `Φ` changes sign under inversion. -/
theorem rademacherPhi_inv (A : SL(2, ℤ)) : rademacherPhi A⁻¹ = -rademacherPhi A := by
  have hd := A.det_coe
  rw [det_fin_two] at hd
  have e00 : A⁻¹ 0 0 = A 1 1 := by simp [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  have e01 : A⁻¹ 0 1 = -A 0 1 := by simp [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  have e10 : A⁻¹ 1 0 = -A 1 0 := by simp [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  have e11 : A⁻¹ 1 1 = A 0 0 := by simp [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  by_cases hc : A 1 0 = 0
  · rw [hc, mul_zero, sub_zero] at hd
    simp only [rademacherPhi, e00, e01, e10, e11, hc, neg_zero, if_true]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h1, h2, div_neg]
  · have h1 : dedekindSum (A 1 1) (A 1 0).natAbs = dedekindSum (A 0 0) (A 1 0).natAbs :=
      dedekindSum_eq_of_mul_modEq_one (Int.ModEq.symm (Int.modEq_iff_dvd.2 (by
        rw [Int.natAbs_dvd]
        exact ⟨A 0 1, by linear_combination hd⟩)))
    simp only [rademacherPhi, e00, e10, e11, if_neg hc, if_neg (neg_ne_zero.2 hc), Int.natAbs_neg,
      h1, Int.sign_neg]
    push_cast
    ring

/-- The shear `T ^ n` on the right adds `n` to `Φ`. -/
theorem rademacherPhi_mul_T_zpow (n : ℤ) (A : SL(2, ℤ)) :
    rademacherPhi (A * ModularGroup.T ^ n) = rademacherPhi A + n := by
  have h := rademacherPhi_T_zpow_mul (-n) A⁻¹
  rw [← neg_inj, ← rademacherPhi_inv, _root_.mul_inv_rev, ← zpow_neg, h, rademacherPhi_inv]
  push_cast
  ring

end FurtherProofs.DInvariant.TorusBundle
