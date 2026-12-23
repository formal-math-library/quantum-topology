/-
The inversion of a spectral curve in exponential variables on the sphere.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.FurtherTheory.ArctanCurve.Functions

/-!
# The inversion of the curve `u = i arctan s²`, `v = -2i arctan s` on the sphere

## Main results

* `FurtherTheory.ArctanCurve.isInversion`: the inversion of the sphere is that of the curve.
-/

noncomputable section

open TopologicalRecursion
open scoped OnePoint

namespace FurtherTheory.ArctanCurve

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The inversion of the sphere is that of the curve. -/
theorem isInversion : IsInversion x ℓ sphereInv :=
  ⟨contMDiff_sphereInv, sphereInv_sphereInv, x_sphereInv, ℓ_sphereInv⟩

end FurtherTheory.ArctanCurve

end
