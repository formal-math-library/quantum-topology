/-
The energy of targets that are pulled back by a diffeomorphism of space.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Lift
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEnds

/-!
# Energies of pulled back targets

The cotangent lift of a diffeomorphism preserves `p dq`, so it turns the form of a target into that
of the target pulled back.

## Main results

* `KnotContact.fderiv_pullBack_apply`: the lift is holomorphic for the structure pulled back.
* `KnotContact.Compactness.Target.form_pullBack`, `KnotContact.Compactness.Target.area_pullBack`.
-/

open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace KnotContact

variable (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)

theorem fderiv_pullBack_apply (J : Phase → Phase →L[ℝ] Phase) (x v : Phase) :
    fderiv ℝ (cotangentLift φ) x (pullBack (cotangentLift φ) J x v) =
      J (cotangentLift φ x) (fderiv ℝ (cotangentLift φ) x v) :=
  (isInvertible_fderiv_cotangentLift φ x).self_apply_inverse _

namespace Compactness.Target

variable {T : Target} {κ : ℝ} {x : Phase}

theorem form_pullBack (x v : Phase) : (T.pullBack φ κ).form x v =
    κ * T.form (cotangentLift φ x) (fderiv ℝ (cotangentLift φ) x v) := by
  rw [form, form, inner_cotangentLift, pullBack, mul_assoc]

/-- The energy of a target that is pulled back. -/
theorem area_pullBack (h : DifferentiableAt ℝ T.weight (cotangentLift φ x)) (v w : Phase) :
    (T.pullBack φ κ).area x v w = κ * T.area (cotangentLift φ x) (fderiv ℝ (cotangentLift φ) x v)
      (fderiv ℝ (cotangentLift φ) x w) := by
  have h1 : fderiv ℝ (T.pullBack φ κ).weight x =
      κ • (fderiv ℝ T.weight (cotangentLift φ x)).comp (fderiv ℝ (cotangentLift φ) x) :=
    ((h.hasFDerivAt.comp x ((contDiff_cotangentLift φ).differentiable (by simp) x).hasFDerivAt
      ).const_mul κ).fderiv
  rw [area, area, h1, inner_cotangentLift, inner_cotangentLift,
    liouvillePairing_fderiv_cotangentLift]
  simp only [pullBack, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  ring

end Compactness.Target

end KnotContact

end
