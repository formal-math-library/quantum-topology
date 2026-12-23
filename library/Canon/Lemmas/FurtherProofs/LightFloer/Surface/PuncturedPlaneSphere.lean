/-
Lemmas of `PuncturedPlaneSphere`, with lighter imports.
-/
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The punctured plane as a twice-punctured sphere

The lemmas of `Surface.PuncturedPlaneSphere` that the proofs of the Floer groups use.

## Main results

* `Surface.isOfType_onePoint_complex'`
-/

open Set Topology Metric Filter OnePoint

namespace Surface

/-- The Riemann sphere, the one-point compactification of the complex plane, is a closed
orientable surface of genus zero. -/
theorem isOfType_onePoint_complex' : IsOfType (OnePoint ℂ) 0 0 0 := by
  have e : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  exact isOfType_of_homeomorph_standard
    (e.trans (Homeomorph.setCongr standard_zero_eq_sphere.symm))

end Surface
