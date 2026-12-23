import Canon.Lemmas.Knot.GordonLitherland.EdgeChart
import Canon.Lemmas.Links2.Proofs.Submanifold.EdgeChart

/-!
# Charts at the edge of a surface in space

`Knot.EdgeParam F C` is a chart of space that flattens the surface `F` onto a half-plane and its
edge `C` onto the edge of the half-plane.

## Main results

* `Published3.Links.EdgeChart.exists_chart_eq_iff`: these are the official boundary slice charts of
  the surface with its edge.
-/

open scoped Manifold ContDiff

namespace Published3.Links.EdgeChart

/-- **Agreement.**  The charts at the edge of a surface in space are the official boundary slice
charts for the surface with this edge as its boundary. -/
theorem exists_chart_eq_iff {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} :
    (∃ e : Knot.EdgeParam F C, e.chart = φ) ↔
      Published2.Submanifold.IsBoundarySliceChartOfPair φ F C 1 {0} :=
  .trans ⟨fun ⟨e, he⟩ => he ▸ ⟨e.mem_atlas, e.image_surface, e.image_edge⟩,
    fun ⟨h, hF, hC⟩ => ⟨⟨φ, h, hF, hC⟩, rfl⟩⟩ Published2.Links.Submanifold.isEdgeChart_iff

end Published3.Links.EdgeChart
