/-
The unit vector field of a bifold in the frames.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FrameVectors
import Canon.Lemmas.FurtherProofs.WebHomology.OfficialFrame

/-!
# Unit vector fields in frames

The components of the unit vector field of a bifold in the frames of the metric give back the field:
at the regular points the combination of the frame is carried to the field of the chart.

## Main results

* `FurtherProofs.Orbifold.Official.isLocalDiffeomorphAt_proj`
* `FurtherProofs.Orbifold.Official.mfderiv_proj_field`
-/

open scoped ContDiff
open Manifold InstantonWeb
open FarTopology.Excision (OrbifoldField)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [CompactSpace M] [T2Space M] {K : Set M} {A : BifoldAtlas 3 (𝓡 3) M K} {g : BifoldMetric A}

/-- The projection to the bifold is a local diffeomorphism at the regular points. -/
theorem isLocalDiffeomorphAt_proj [IsManifold (𝓡 3) ∞ M] {y : Over A}
    (hy : y ∈ (regular : Set (Over A))) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (proj : Over A → Bifold A) y :=
  WebHomology.isLocalDiffeomorphAt_chart_coord fun h =>
    (A.chart_mem_iff _ _ y.coord_mem).1 h (mem_regular_iff.1 hy)

/-- **The field over a chosen regular point** is the field of its chart. -/
theorem mfderiv_proj_field (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    (ξ : OrbifoldField g) {p : Bifold A} (hp : (lift p : Over A) ∈ (regular : Set (Over A))) :
    mfderiv (𝓡 3) (𝓡 3) (proj : Over A → Bifold A) (lift p)
      (∑ j, fieldValue hA ξ p j • (metricFrame g ho hA).cover.frame j (lift p)) =
        mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart (Over.index (lift p))) (Over.coord (lift p))
          (ξ.toFun (Over.index (lift p)) (Over.coord (lift p))) :=
  (congrArg (fun f : Over A → M => mfderiv (𝓡 3) (𝓡 3) f (lift p) _)
    (funext fun y => (chart_coord y).symm)).trans
    ((mfderiv_chart_sum_smul_frame g hA ho ((A.contMDiffAt_chart _ _ (Over.coord_mem _)
      (mem_regular_iff.1 hp)).mdifferentiableAt (by simp)) _).trans
        (congrArg (fun v => mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart (Over.index (lift p)))
          (Over.coord (lift p)) (WithLp.toLp 2 v)) (root_mulVec_fieldValue hA ξ p)))

end FurtherProofs.Orbifold.Official
