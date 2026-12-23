import Canon.Lemmas.FurtherNotions.FredholmK.Gradation

/-!
# The difference of two gradations

The difference of a second gradation of a twisted graded Hilbert bundle and the first one.

## Main definitions

* `FurtherNotions.TwistedHilbertBundle.SecondGradation.diff`: the difference.
-/

noncomputable section

open KTheory
open scoped InnerProductSpace

namespace FurtherNotions

namespace TwistedHilbertBundle

variable {τ : EquivariantTwist} (H : TwistedHilbertBundle τ)

/-- The first gradation as a second one. -/
def gradingAsSecond : H.SecondGradation where
  toFun := H.grading
  isField := ⟨H.isSelfAdjoint_grading, H.op_grading⟩
  mul_self := H.grading_mul_self

variable {H}

namespace SecondGradation

variable (η : H.SecondGradation)

/-- A second gradation is isometric. -/
lemma norm_toFun (x : τ.space) (v : H.fiber) : ‖η.toFun x v‖ = ‖v‖ := by
  have h : ⟪η.toFun x v, η.toFun x v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, (η.isField.isSelfAdjoint x).adjoint_eq]
    exact congrArg _ (DFunLike.congr_fun (η.mul_self x) v)
  have h' : ‖η.toFun x v‖ ^ 2 = ‖v‖ ^ 2 := by
    have := congrArg RCLike.re h
    rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- The difference of a second gradation and the first one. -/
def diff (x : τ.space) : H.fiber →L[ℂ] H.fiber := η.toFun x - H.grading x

/-- The values of the difference. -/
lemma diff_apply (x : τ.space) (v : H.fiber) : η.diff x v = η.toFun x v - H.grading x v := rfl

/-- The difference depends continuously on the point. -/
lemma continuous_diff : Continuous η.diff := η.toFun.continuous.sub H.grading.continuous

/-- The difference is self-adjoint. -/
lemma isSelfAdjoint_diff (x : τ.space) : IsSelfAdjoint (η.diff x) :=
  (η.isField.isSelfAdjoint x).sub (H.isSelfAdjoint_grading x)

/-- The difference moves across the inner product. -/
lemma inner_diff (x : τ.space) (v w : H.fiber) : ⟪η.diff x v, w⟫_ℂ = ⟪v, η.diff x w⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, (η.isSelfAdjoint_diff x).adjoint_eq]

/-- The difference has the parity `c`. -/
lemma op_diff (e : τ.extension.carrier) (x : τ.space) (v : H.fiber) :
    H.op e x (η.diff x v) = ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
      η.diff (τ.act (τ.extension.ext.rightHom e) x) (H.op e x v) := by
  rw [diff_apply, map_sub, η.isField.op_apply, H.op_grading, ← smul_sub, diff_apply]

/-- The real part of the pairing of the first gradation with the difference. -/
lemma re_inner_grading_diff (x : τ.space) (v : H.fiber) :
    2 * (⟪H.grading x v, η.diff x v⟫_ℂ).re = -‖η.diff x v‖ ^ 2 := by
  have h₁ : ‖η.toFun x v‖ ^ 2 = ‖H.grading x v‖ ^ 2 + 2 * (⟪H.grading x v, η.diff x v⟫_ℂ).re +
      ‖η.diff x v‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) (H.grading x v) (η.diff x v)
    rwa [diff_apply, add_sub_cancel] at this
  rw [η.norm_toFun, show ‖H.grading x v‖ = ‖v‖ from H.gradingAsSecond.norm_toFun x v] at h₁
  linarith

end SecondGradation

end TwistedHilbertBundle

end FurtherNotions

end
