/-
The circles of a diagram of a simply connected manifold span.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.Proofs.DiagramSpan
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Spanned

/-!
# Diagrams of simply connected manifolds are spanned

The sum formula for the windings along a loop of a diagram of a simply connected manifold says
that the windings along its circles span.

## Main results

* `FloerAnalysis.PointedDiagram.IsDiagramOf.isSpanned`: the statement.
-/

open Set Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.PointedDiagram

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram}

/-- The circles of a diagram of a simply connected manifold span. -/
theorem IsDiagramOf.isSpanned [SimplyConnectedSpace M] (h : D.IsDiagramOf o) : D.IsSpanned := by
  intro c
  obtain ⟨n, m, hnm⟩ := h.degree_eq_sum c
  have hc : degree c = ∑ i, n i • degree ⟨D.lower i, D.isCurveFamily_lower.continuous i⟩ +
      ∑ i, m i • degree ⟨D.upper i, D.isCurveFamily_upper.continuous i⟩ :=
    LinearMap.ext fun a => by
      obtain ⟨u, rfl⟩ := cls_surjective a
      simp [hnm u]
  rw [hc]
  refine add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
  · exact degree_mem_windingSpan (D.lower_isSmoothEmbedding i).isEmbedding (Or.inl ⟨i, rfl⟩)
  · exact degree_mem_windingSpan (D.upper_isSmoothEmbedding i).isEmbedding (Or.inr ⟨i, rfl⟩)

end FurtherProofs.RationalSurgery.FloerAnalysis.PointedDiagram
