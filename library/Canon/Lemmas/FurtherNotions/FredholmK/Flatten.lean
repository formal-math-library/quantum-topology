import Canon.Lemmas.FurtherNotions.FredholmK.Gradation
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Data.Real.Sign

/-!
# The sign of a gapped family of operators

A family of self-adjoint operators of the parity `c` whose spectra avoid a neighbourhood of zero has
a sign, which is a second gradation.

## Main definitions

* `FurtherNotions.clamp`: a continuous function that is the sign away from zero.
* `FurtherNotions.TwistedHilbertBundle.IsField.flatten`: the sign of a gapped family.
-/

noncomputable section

open KTheory
open scoped InnerProductSpace

namespace FurtherNotions

/-- A continuous function that is the sign away from zero. -/
def clamp (t : ℝ) : ℝ := max (-1) (min 1 (2 * t))

lemma continuous_clamp : Continuous clamp := by
  unfold clamp
  fun_prop

lemma clamp_neg (t : ℝ) : clamp (-t) = -clamp t := by
  rw [clamp, clamp, ← min_neg_neg, neg_neg, mul_neg, ← max_neg_neg, max_min_distrib_left]
  simp

/-- Away from zero the function is the sign. -/
lemma clamp_eq_sign {t : ℝ} (h : 1 ≤ 2 * t ^ 2) : clamp t = Real.sign t := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [Real.sign_of_neg ht, clamp, min_eq_right (by linarith), max_eq_left (by nlinarith)]
  · have ht' : 0 < t := ht.lt_of_ne (by rintro rfl; norm_num at h)
    rw [Real.sign_of_pos ht', clamp, min_eq_left (by nlinarith), max_eq_right (by norm_num)]

lemma clamp_mul_self {t : ℝ} (h : 1 ≤ 2 * t ^ 2) : clamp t * clamp t = 1 := by
  rw [clamp_eq_sign h]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [Real.sign_of_neg ht]
  · norm_num at h
  · simp [Real.sign_of_pos ht]

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The spectrum of an operator that is bounded below avoids a neighbourhood of zero. -/
lemma one_le_of_mem_spectrum {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (h : ∀ v, ‖v‖ ^ 2 ≤ 2 * ‖A v‖ ^ 2) {t : ℝ} (ht : t ∈ spectrum ℝ A) : 1 ≤ 2 * t ^ 2 := by
  have e : cfc (fun t : ℝ => 2 * t ^ 2) A = A * A + A * A := by
    rw [cfc_const_mul _ _ _ (by fun_prop), cfc_pow_id A 2, pow_two, two_smul]
  have hv (v : E) : ⟪A (A v), v⟫_ℂ = ⟪A v, A v⟫_ℂ := hA.isSymmetric (A v) v
  have hAA : IsSelfAdjoint (A * A) := (hA.commute_iff hA).1 rfl
  refine (one_le_cfc_iff (fun t : ℝ => 2 * t ^ 2) A (by fun_prop)).1 ?_ t ht
  rw [e, ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(hAA.add hAA).sub (.one _), fun v => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, add_apply, inner_sub_left,
    inner_add_left, mul_apply_eq_comp, hv, map_sub, map_add, one_apply_eq_self,
    inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  linarith [h v]

/-- An involution is its own sign. -/
lemma cfc_clamp_of_mul_self {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (h : A * A = 1) :
    cfc clamp A = A := by
  have e : cfc (fun t : ℝ => t ^ 2) A = 1 := by rw [cfc_pow_id A 2, pow_two, h]
  conv_rhs => rw [← cfc_id' ℝ A]
  refine cfc_congr fun t ht => ?_
  have h₁ := (one_le_cfc_iff (fun t : ℝ => t ^ 2) A (by fun_prop)).1 e.ge t ht
  have h₂ := (cfc_le_one_iff (fun t : ℝ => t ^ 2) A (by fun_prop)).1 e.le t ht
  rcases sq_eq_one_iff.1 (le_antisymm h₂ h₁) with rfl | rfl <;> norm_num [clamp]

/-- Maps that carry an operator to an involution carry its sign to the involution. -/
lemma map_cfc_clamp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {A : E →L[ℂ] E} {B : F →L[ℂ] F} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hB₂ : B * B = 1)
    {P : E →L[ℂ] F} (h : ∀ v, P (A v) = B (P v)) (v : E) : P (cfc clamp A v) = B (P v) := by
  have h₁ := map_cfc_of_intertwine hA hB (W := P.restrictScalars ℝ) h continuous_clamp v
  rwa [cfc_clamp_of_mul_self hB hB₂] at h₁

end Operator

namespace TwistedHilbertBundle

variable {τ : EquivariantTwist} {H : TwistedHilbertBundle τ} {A : C(τ.space, H.fiber →L[ℂ] H.fiber)}

/-- The sign of a gapped family. -/
def IsField.flatten (hA : H.IsField A) (h : ∀ x v, ‖v‖ ^ 2 ≤ 2 * ‖A x v‖ ^ 2) :
    H.SecondGradation where
  toFun := ⟨fun x => cfc clamp (A x),
    continuous_cfc_operator A.continuous hA.isSelfAdjoint continuous_clamp⟩
  isField := ⟨fun x => cfc_predicate _ _, fun e x v => by
    have hf : Continuous clamp := continuous_clamp
    rcases Int.units_eq_one_or (τ.paritySign (τ.extension.ext.rightHom e)) with he | he
    · have hop (v : H.fiber) : H.op e x (A x v) =
          A (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v) := by simp [hA.op_apply, he]
      simpa [he] using map_cfc_of_intertwine (hA.isSelfAdjoint x) (hA.isSelfAdjoint _) hop hf v
    · have hop (v : H.fiber) : H.op e x (A x v) =
          (-A (τ.act (τ.extension.ext.rightHom e) x)) (H.op e x v) := by simp [hA.op_apply, he]
      have hn := map_cfc_of_intertwine (hA.isSelfAdjoint x) (hA.isSelfAdjoint _).neg hop hf v
      rw [← cfc_comp_neg clamp _ (by fun_prop) (hA.isSelfAdjoint _)] at hn
      simpa [he, clamp_neg, cfc_neg] using hn⟩
  mul_self x := by
    have hf : Continuous clamp := continuous_clamp
    rw [ContinuousMap.coe_mk, ← cfc_mul _ _ _ (by fun_prop) (by fun_prop),
      cfc_congr (g := fun _ => 1) fun t ht => clamp_mul_self
        (one_le_of_mem_spectrum (hA.isSelfAdjoint x) (h x) ht), cfc_const_one ℝ (A x)
        (hA.isSelfAdjoint x)]

/-- The sign of a family that agrees with the gradation up to compact operators agrees with it up to
compact operators. -/
lemma IsField.isCompactOperator_flatten_sub (hA : H.IsField A)
    (h : ∀ x v, ‖v‖ ^ 2 ≤ 2 * ‖A x v‖ ^ 2) {x : τ.space}
    (hc : IsCompactOperator (A x - H.grading x : H.fiber →L[ℂ] H.fiber)) :
    IsCompactOperator ((hA.flatten h).toFun x - H.grading x : H.fiber →L[ℂ] H.fiber) := by
  have hf : Continuous clamp := continuous_clamp
  have h₁ : IsCompactOperator (cfc (fun t => clamp t - t) (A x) : H.fiber →L[ℂ] H.fiber) := by
    refine isCompactOperator_cfc (g := fun t => t ^ 2 - 1) (by fun_prop) (by fun_prop) ?_
      fun t ht => ?_
    · have e : cfc (fun t : ℝ => t ^ 2 - 1) (A x) = (A x - H.grading x) * A x +
          H.grading x * (A x - H.grading x) := by
        have := hA.isSelfAdjoint x
        rw [cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_pow_id (A x) 2, cfc_const_one ℝ (A x),
          sub_mul, mul_sub, H.grading_mul_self, pow_two]
        abel
      rw [e]
      exact (hc.comp_clm _).add (hc.clm_comp _)
    · rcases sq_eq_one_iff.1 (sub_eq_zero.1 ht) with rfl | rfl <;> norm_num [clamp]
  have e : (hA.flatten h).toFun x - H.grading x =
      cfc (fun t => clamp t - t) (A x) + (A x - H.grading x) := by
    have := hA.isSelfAdjoint x
    rw [cfc_sub _ _ _ (by fun_prop) (by fun_prop), cfc_id' ℝ (A x)]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [e]
  exact h₁.add hc

end TwistedHilbertBundle

end FurtherNotions

end
