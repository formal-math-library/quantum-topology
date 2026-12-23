import Canon.Lemmas.FurtherNotions.FredholmK.Flatten

/-!
# Second gradations that agree with the first where the angle is acute

The angle between the two gradations is doubled where it is obtuse, and made zero where it is acute.
The new second gradation is joined to the old one by a path.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.SecondGradation.cut`: the new gradation.

## Main results

* `FurtherNotions.TwistedHilbertBundle.SecondGradation.exists_path_cut`: the path.
-/

noncomputable section

open KTheory
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

variable {τ : EquivariantTwist}

namespace TwistedHilbertBundle.SecondGradation

variable {H : TwistedHilbertBundle τ} (η : H.SecondGradation)

lemma commute_neg_self (x : τ.space) : Commute (η.neg x) (η.toFun x) :=
  (η.commute_cos_self x).cfc_real _

/-- The gradations joining the second gradation to the new one, before they are made involutions. -/
def cutField (t : ℝ) (x : τ.space) : H.fiber →L[ℂ] H.fiber :=
  t • H.grading x + (1 - t) • η.toFun x + (2 * t) • (η.neg x * η.toFun x)

lemma isSelfAdjoint_cutField (t : ℝ) (x : τ.space) : IsSelfAdjoint (η.cutField t x) :=
  ((IsSelfAdjoint.smul (.all t) (H.isSelfAdjoint_grading x)).add
    (IsSelfAdjoint.smul (.all (1 - t)) (η.isField.isSelfAdjoint x))).add
    (IsSelfAdjoint.smul (.all (2 * t)) (((cfc_predicate _ _ : IsSelfAdjoint (η.neg x)).commute_iff
      (η.isField.isSelfAdjoint x)).1 (η.commute_neg_self x)))

lemma continuous_cutField : Continuous fun p : ℝ × τ.space => η.cutField p.1 p.2 := by
  have h₁ : Continuous fun p : ℝ × τ.space => η.neg p.2 := η.continuous_neg.comp continuous_snd
  unfold cutField
  fun_prop

lemma cutField_mul_self (t : ℝ) (x : τ.space) : η.cutField t x * η.cutField t x =
    (t ^ 2 + (1 - t) ^ 2) • 1 + (2 * t * (1 - t)) • (η.pos x + η.neg x) := by
  have hg := H.grading_mul_self x
  have hy := η.mul_self x
  have h₁ := (η.commute_neg_grading x).eq
  have h₂ := (η.commute_neg_self x).eq
  have h₃ := η.add_eq_two_smul_cos x
  have h₄ := η.neg_mul_pos x
  rw [← η.pos_sub_neg] at h₃
  unfold cutField
  generalize H.grading x = g at *
  generalize η.toFun x = y at *
  generalize η.pos x = p at *
  generalize η.neg x = c at *
  have e₁ : y * g = (2 : ℝ) • (p - c) - g * y := eq_sub_of_add_eq' h₃
  have e₂ : g * (c * y) = c * (g * y) := by rw [← mul_assoc, ← h₁, mul_assoc]
  have e₃ : y * (c * y) = c := by rw [← mul_assoc, ← h₂, mul_assoc, hy, mul_one]
  have e₄ : c * y * g = (-2 : ℝ) • (c * c) - c * (g * y) := by
    rw [mul_assoc, e₁, mul_sub, mul_smul_comm, mul_sub, h₄]
    module
  have e₅ : c * y * y = c := by rw [mul_assoc, hy, mul_one]
  have e₆ : c * y * (c * y) = c * c := by rw [mul_assoc, e₃]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hg, hy, e₁, e₂, e₃, e₄, e₅, e₆]
  module

/-- The joining operators are bounded below. -/
lemma norm_sq_le_cutField {t : ℝ} (ht : t ∈ I) (x : τ.space) (v : H.fiber) :
    ‖v‖ ^ 2 ≤ 2 * ‖η.cutField t x v‖ ^ 2 := by
  have h₁ : 0 ≤ η.pos x + η.neg x := add_nonneg (cfc_nonneg fun t _ => le_max_right _ _)
    (cfc_nonneg fun t _ => le_max_right _ _)
  have h₂ := ((ContinuousLinearMap.nonneg_iff_isPositive _).1 h₁).re_inner_nonneg_left v
  have h₃ : ‖η.cutField t x v‖ ^ 2 = RCLike.re ⟪(η.cutField t x * η.cutField t x) v, v⟫_ℂ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact congrArg RCLike.re ((η.isSelfAdjoint_cutField t x).isSymmetric (η.cutField t x v) v).symm
  have h₄ : RCLike.re ⟪(η.cutField t x * η.cutField t x) v, v⟫_ℂ = (t ^ 2 + (1 - t) ^ 2) * ‖v‖ ^ 2 +
      2 * t * (1 - t) * RCLike.re ⟪(η.pos x + η.neg x) v, v⟫_ℂ := by
    rw [cutField_mul_self, ← inner_self_eq_norm_sq (𝕜 := ℂ) v, add_apply, smul_apply, smul_apply,
      one_apply_eq_self, inner_add_left, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left,
      inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal, map_add]
    exact congrArg₂ (· + ·) (Complex.re_ofReal_mul _ _) (Complex.re_ofReal_mul _ _)
  rw [h₃, h₄]
  nlinarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) h₂, sq_nonneg (2 * t - 1),
    sq_nonneg ‖v‖, mul_nonneg (sq_nonneg (2 * t - 1)) (sq_nonneg ‖v‖)]

lemma isField_cutField (t : ℝ) : H.IsField ⟨η.cutField t, η.continuous_cutField.comp
    (continuous_const.prodMk continuous_id)⟩ where
  isSelfAdjoint := η.isSelfAdjoint_cutField t
  op_apply e x v := by
    show H.op e x (t • H.grading x v + (1 - t) • η.toFun x v + (2 * t) • η.neg x (η.toFun x v)) =
      ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) • (t • H.grading _ (H.op e x v) +
        (1 - t) • η.toFun _ (H.op e x v) + (2 * t) • η.neg _ (η.toFun _ (H.op e x v)))
    rw [map_add, map_add, map_smul, map_smul, map_smul, η.op_neg, H.op_grading, η.isField.op_apply,
      map_smul]
    module

/-- The second gradation with its angle to the first doubled where it is obtuse, and made zero where
it is acute. -/
def cut : H.SecondGradation where
  toFun := _
  isField := η.isField_cutField 1
  mul_self x := by
    show η.cutField 1 x * η.cutField 1 x = 1
    rw [cutField_mul_self]
    norm_num

lemma cut_apply (x : τ.space) (v : H.fiber) :
    η.cut.toFun x v = H.grading x v + (2 : ℝ) • η.neg x (η.toFun x v) := by
  show (1 : ℝ) • H.grading x v + (1 - 1 : ℝ) • η.toFun x v + (2 * 1 : ℝ) • η.neg x (η.toFun x v) = _
  simp

/-- **The new second gradation is joined to the old one.** -/
theorem exists_path_cut : ∃ ζ : I → H.SecondGradation,
    (Continuous fun p : I × τ.space => (ζ p.1).toFun p.2) ∧ ζ 0 = η ∧ ζ 1 = η.cut := by
  refine ⟨fun t => (η.isField_cutField t).flatten fun x => η.norm_sq_le_cutField t.2 x,
    continuous_cfc_operator (η.continuous_cutField.comp
      (f := fun p : I × τ.space => ((p.1 : ℝ), p.2)) (by fun_prop))
      (fun p => η.isSelfAdjoint_cutField p.1 p.2) continuous_clamp, ?_, ?_⟩
  · refine SecondGradation.ext (ContinuousMap.ext fun x => ?_)
    have e : η.cutField 0 x = η.toFun x := by simp [cutField]
    show cfc clamp (η.cutField 0 x) = η.toFun x
    rw [e, cfc_clamp_of_mul_self (η.isField.isSelfAdjoint x) (η.mul_self x)]
  · exact SecondGradation.ext (ContinuousMap.ext fun x =>
      cfc_clamp_of_mul_self (η.cut.isField.isSelfAdjoint x) (η.cut.mul_self x))

end TwistedHilbertBundle.SecondGradation

end FurtherNotions

end
