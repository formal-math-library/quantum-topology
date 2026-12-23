/-
The frames of a positive bifold keep the orientation.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.Manifold.Orientation.SphereFrame.Basic
import Canon.Lemmas.FurtherProofs.WebHomology.OfficialFrame

/-!
# Frames of positive bifolds

The charts of a positive atlas preserve the orientation of the manifold, and so do the frames of a
metric of the bifold.

## Main result

* `FarTopology.Excision.PositiveAtlas.isOver_metricFrame`
-/

open scoped Manifold
open InstantonWeb
open FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.PositiveAtlas

variable {X : TwistedLink} (p : PositiveAtlas X.orientation X.link)

/-- The charts preserve orientations. -/
theorem preservesAt_chart {i : p.atlas.Index} {x : Coord 3} (hx : p.atlas.IsRegularPoint i x) :
    (Manifold.Orientation.euclidean 3).PreservesAt X.orientation (p.atlas.chart i) x := by
  obtain ⟨c, hc, hc'⟩ :=
    FurtherProofs.InstantonKnot.exists_basis_of_frameSign_eq_one (p.isPositive i x hx)
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))).symm
  have hb (k) : b k = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ) := by
    simp [b]
  refine Manifold.Orientation.preservesAt_of_basis rfl b (Module.Basis.orientation_reindex _ _) c
    hc' fun k => ?_
  rw [hc]
  exact congrArg _ (hb k)

/-- The orientation of the manifold, on the bifold. -/
def orientation : Manifold.Orientation (𝓡 3) (Bifold p.atlas) := X.orientation

/-- **The frames are positive.** -/
theorem isOver_metricFrame (g : BifoldMetric p.atlas) (hp : ∀ i, Convex ℝ (p.atlas.domain i)) :
    (metricFrame g p.isOriented hp).IsOver p.orientation :=
  FurtherProofs.WebHomology.isOver_metricFrame g p.isOriented hp fun i x hx hf =>
    ⟨(p.atlas.contMDiffAt_chart i x hx hf).mdifferentiableAt (by simp),
      p.preservesAt_chart ⟨hx, hf⟩⟩

end FarTopology.Excision.PositiveAtlas
