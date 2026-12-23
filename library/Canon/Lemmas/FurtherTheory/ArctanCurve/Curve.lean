/-
A spectral curve in exponential variables on the sphere.
-/
import Canon.Analysis.Complex.TopologicalRecursion.EynardOrantin
import Canon.Lemmas.FurtherTheory.ArctanCurve.Functions
import Canon.Lemmas.FurtherTheory.LogCurve.Sphere
import Canon.Lemmas.StatementNotions.EynardOrantin.Polynomial

/-!
# The curve `u = i arctan s²`, `v = -2i arctan s` on the sphere

## Main definitions

* `FurtherTheory.ArctanCurve.curve`: the spectral curve, with the empty basis of cycles.
-/

noncomputable section

open TopologicalRecursion EynardOrantin
open scoped Manifold OnePoint

namespace FurtherTheory.ArctanCurve

open Canon.Models.RiemannSphereOnePoint SphereForms

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The curve with `u = i arctan s²` and `v = -2i arctan s`, up to constants. -/
def curve : SpectralCurve x ℓ noCycles noCycles where
  meromorphic := meromorphic
  exists_finite_injOn := exists_finite_injOn
  exists_irreducible := exists_irreducible (fun p => (meromorphic p).1) fun p => (meromorphic p).2
  exists_regular := ⟨(0 : ℂ), regular (by simp [ramification])⟩
  isMarking := Sphere.isMarking _ _
  bergman := bergman
  isNormalised := SphereForms.isNormalised _
  ramification := ramification
  mem_ramification := mem_ramification_iff
  conj _ z := -z
  isDeckInvolution_conj _ := isDeckInvolution
  regular _ := regular
  deriv_ne_zero _ hp h := dlog_ℓ_ne_zero hp (by rw [dlog, logDeriv_apply, h, zero_div])

/-- The differential of `u` on the curve. -/
theorem curve_du : curve.du = dx := du_eq

/-- The differential of `v` on the curve. -/
theorem curve_dv : curve.dv = dy := dv_eq

/-- The sphere has no periods. -/
theorem isPeriodData (η : Fin 0 → OnePoint ℂ → ℂ) (τ : Matrix (Fin 0) (Fin 0) ℂ) :
    IsPeriodData noCycles noCycles η τ :=
  ⟨Sphere.isMarking _ _, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

end FurtherTheory.ArctanCurve

end
