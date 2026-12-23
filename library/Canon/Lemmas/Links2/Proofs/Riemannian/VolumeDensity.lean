/-
The density of the Riemannian measure in a patch.
-/
import Canon.Lemmas.Manifold.EllipticPatch.Volume
import Canon.Published3.Riemannian.VolumeDensity

/-!
# The density of the volume form

The density of the Riemannian measure in a patch, `EllipticPatch.Patch.density`, is the official
density `√(det g_ij)` of the volume form of the metric in the coordinates of the patch,
`Published3.Riemannian.volumeDensity`.

## Main results

* `Published2.Links.Riemannian.density_eq_volumeDensity`: the two densities agree.
* `Published2.Links.Riemannian.volDensity_eq_volumeDensity`: so does the density of a metric in
  coordinates in the computations with Ricci flow.
-/

open Bundle
open scoped Manifold ContDiff
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Published2.Links.Riemannian

variable {n : ℕ}

/-- The density `Riemannian.Coord.volDensity` of a metric in coordinates is the official one, for
every field of bilinear forms. -/
theorem volDensity_eq_volumeDensity (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    _root_.Riemannian.Coord.volDensity g = Published3.Riemannian.volumeDensity g :=
  rfl

/-- **The density in a patch.**  The density of the Riemannian measure of `g` in a patch `P` is the
official density of the volume form of `g`, written in the coordinates of the patch, for all
patches, metrics and points. -/
theorem density_eq_volumeDensity {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (P : EllipticPatch.Patch n M)
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (y : Fin n → ℝ) :
    P.density g y =
      Published3.Riemannian.volumeDensity (chartMetric g.inner P.euclidean) (WithLp.toLp 2 y) :=
  rfl

end Published2.Links.Riemannian
