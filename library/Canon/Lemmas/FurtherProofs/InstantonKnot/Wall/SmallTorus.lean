/-
The product of the round sphere and a smaller flat torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineStretch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.NearWall

/-!
# The product with a smaller torus

The metrics near the wall as metrics in their own right, with the line bundle of constant curvature
over them.

## Main definitions

* `FurtherProofs.InstantonKnot.wallMetric`: the product of the sphere and a flat torus.
* `FurtherProofs.InstantonKnot.wallLine`: the line bundle.

## Main results

* `FurtherProofs.InstantonKnot.volume_wallMetric`: the volume.
* `FurtherProofs.InstantonKnot.hasConstantCurvature_wallLine`: the curvature.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Metric Real

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The product of the round sphere and a flat torus; the quotient of their areas is
`exp (2 * r)`. -/
def wallMetric (r : ℝ) : MetricFrame ((𝓡 2).prod (𝓡 2))
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) 4 := wallFrame.stretch (wallStretch r)

/-- The line bundle of constant curvature over the product. -/
def wallLine (r : ℝ) : LineBundle (wallMetric r) :=
  (LineBundle.prod hopfLine squareLine).stretch (T := wallFrame) (wallStretch r)

/-- The measure of the product. -/
theorem volume_wallMetric_eq_smul (r : ℝ) :
    (wallMetric r).volume = ENNReal.ofReal ((exp r ^ 2)⁻¹) • wallFrame.volume := by
  refine (wallStretch r).volume_stretch.trans (Eq.trans ?_ (withDensity_const _))
  simp [wallStretch, MetricFrame.IsSurfaceTimesPlane.planeStretch, Matrix.det_diagonal,
    Fin.prod_univ_four, sq]

/-- The volume of the product. -/
theorem volume_wallMetric (r : ℝ) : (wallMetric r).volume.real univ = (π / exp r) ^ 2 := by
  rw [volume_wallMetric_eq_smul, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by positivity), volume_wallFrame]
  field_simp

/-- The product is the product of a surface and a flat plane. -/
theorem isSurfaceTimesPlane_wallMetric (r : ℝ) : (wallMetric r).IsSurfaceTimesPlane 4 :=
  isSurfaceTimesPlane_wallFrame.isSurfaceTimesPlane_stretch (exp_pos r)

/-- **The curvature of the line bundle.** -/
theorem hasConstantCurvature_wallLine (r : ℝ) : (wallLine r).toMetricBundle.HasConstantCurvature
    (LinearMap.mulLeft ℝ Complex.I) 2 (exp r ^ 2 * 2) := by
  have h := isSurfaceTimesPlane_wallFrame.hasConstantCurvature_stretch (exp_pos r)
    (LineBundle.hasConstantCurvature_prod (c₁ := 2) (c₂ := 2)
      (fun _ _ hk => (gaugeCurvature_hopfLine hk).trans (by simp))
        fun _ _ hl => (gaugeCurvature_squareLine hl).trans (by simp))
  exact (LineBundle.toMetricBundle_stretch (T := wallFrame) (hopfLine.prod squareLine)
    (wallStretch r)).symm ▸ h

end FurtherProofs.InstantonKnot
