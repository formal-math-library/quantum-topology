/-
Lemmas of `CapDomain`, with lighter imports.
-/
import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Planar domains bounded by caps

The lemmas of `Manifold.CapDomain` that the proofs of the Floer groups use.

## Main results

* `Manifold.complexCross'`
* `Manifold.det_eq_complexCross'`
-/

open Set Function Filter Metric Complex

open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace Manifold

/-- The oriented area spanned by two vectors of the plane. -/
def complexCross' (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- The determinant of a real linear map of the plane is the area of the images of `1` and `I`. -/
theorem det_eq_complexCross' (L : ℂ →L[ℝ] ℂ) : L.det = complexCross' (L 1) (L Complex.I) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, complexCross']
  ring

end Manifold
