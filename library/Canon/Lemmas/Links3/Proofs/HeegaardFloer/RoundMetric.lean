/-
The round metric of the Riemann sphere in the proofs as the official Fubini–Study metric.
-/
import Canon.Lemmas.HeegaardFloer.SphereMetric
import Canon.Published3.Riemannian.FubiniStudyMetric

/-!
# The round metric of the Riemann sphere

The proofs on Heegaard Floer theory use the round metric of the Riemann sphere `ℂ ∪ {∞}` as a
Riemannian metric on the manifold.  In the coordinate `z` of the plane, and in the coordinate
`1 / z` at infinity, it is the official Fubini–Study metric.

## Main results

* `Published3.Links.RoundMetric.inner_eq`, with `inner_coe` and `inner_infty`
-/

open Canon.Models.RiemannSphereOnePoint HeegaardFloer.SphereMetric

namespace Published3.Links.RoundMetric

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The flat form times the factor of the metric is the Fubini–Study metric. -/
theorem factor_smul_flatForm (z v w : ℂ) :
    factor z * (Complex.reCLM.smulRight Complex.reCLM +
      Complex.imCLM.smulRight Complex.imCLM : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) v w =
      fubiniStudyMetric z v w := by
  rw [show (Complex.reCLM.smulRight Complex.reCLM +
      Complex.imCLM.smulRight Complex.imCLM : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) v w =
      v.re * w.re + v.im * w.im by simp, factor, Complex.normSq_eq_norm_sq]
  change _ = ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ * inner ℝ v w
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **The round metric of the proofs is the Fubini–Study metric** in the chart at each point. -/
theorem inner_eq (x : OnePoint ℂ) (v w : ℂ) :
    roundMetric.inner x v w = fubiniStudyMetric (chartAt ℂ x x) v w :=
  factor_smul_flatForm _ v w

/-- At a point `z` of the plane the round metric is the Fubini–Study metric at `z`. -/
theorem inner_coe (z v w : ℂ) :
    roundMetric.inner (z : OnePoint ℂ) v w = fubiniStudyMetric z v w :=
  (inner_eq z v w).trans (congrArg (fubiniStudyMetric · v w) (chartZero_coe z))

/-- At infinity, in the coordinate `1 / z`, the round metric is the Fubini–Study metric at `0`. -/
theorem inner_infty (v w : ℂ) :
    roundMetric.inner (OnePoint.infty : OnePoint ℂ) v w = fubiniStudyMetric 0 v w :=
  (inner_eq OnePoint.infty v w).trans (congrArg (fubiniStudyMetric · v w) (chartZero_coe 0))

end Published3.Links.RoundMetric
