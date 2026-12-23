import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.BlochWignerDeriv
import Canon.Published2.RegulatorForm

/-!
# The differential of the Bloch–Wigner function

The differential of the Bloch–Wigner function in the proofs, `Canon.blochWignerDifferential`, is the
official regulator form of the two functions `z` and `1 - z`.

## Main statement

* `Published2.Links.RegulatorForm.blochWignerDifferential_eq`
-/

namespace Published2.Links.RegulatorForm

/-- **The differential of the Bloch–Wigner function is the regulator form** of `z` and `1 - z`, at
every complex number. -/
theorem blochWignerDifferential_eq :
    Canon.blochWignerDifferential = RegulatorForm.regulatorForm id (fun z : ℂ => 1 - z) := by
  funext z
  refine ContinuousLinearMap.ext fun h => ?_
  rw [Canon.blochWignerDifferential_apply, RegulatorForm.regulatorForm, fderiv_id, fderiv_const_sub,
    fderiv_fun_id]
  simp [div_eq_inv_mul]
  ring

end Published2.Links.RegulatorForm
