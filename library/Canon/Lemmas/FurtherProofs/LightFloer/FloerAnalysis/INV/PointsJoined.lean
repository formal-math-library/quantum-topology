/-
Lemmas of `PointsJoined`, with lighter imports.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.INV.FreeJoined

/-!
# Free stabilisation at any point

The lemmas of `FloerAnalysis.INV.PointsJoined` that the proofs of the Floer groups use.

## Main results

* `FloerAnalysis.INV.dense_compl_marks'`
* `FloerAnalysis.INV.neBot_punctured'`
-/

open Set Function Topology Filter

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {X : PointedDiagram}

/-- A point of a surface is no isolated point. -/
theorem neBot_punctured' {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (p : S) :
    NeBot (𝓝[≠] p) := by
  refine neBot_iff.2 fun hbot => ?_
  have ho := (chartAt ℂ p).isOpen_image_of_subset_source
    (isOpen_singleton_iff_punctured_nhds p |>.2 hbot)
    (singleton_subset_iff.2 (mem_chart_source ℂ p))
  rw [image_singleton] at ho
  exact not_isOpen_singleton _ ho

/-- The points off the marks are dense. -/
theorem dense_compl_marks' (X : PointedDiagram) : Dense (marks' X)ᶜ := by
  have : ∀ p : X.Surface, NeBot (𝓝[≠] p) := fun p => neBot_punctured' p
  rw [marks', compl_union, compl_union, ← sdiff_eq]
  exact Dense.sdiff_finite (.inter_of_isOpen_left (dense_compl_iUnion_range X.isCurveFamily_lower)
    (dense_compl_iUnion_range X.isCurveFamily_upper)
    (isClosed_iUnion_of_finite fun i => (X.isClosed_circles i).1).isOpen_compl) (finite_range X.w)

end FloerAnalysis.INV

end
