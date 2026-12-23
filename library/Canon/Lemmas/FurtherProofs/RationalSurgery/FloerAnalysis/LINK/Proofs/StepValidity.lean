/-
Balanced diagrams are valid, and diagrams of links in the three-sphere are balanced.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.Proofs.DiagramSpan
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Spanned

/-!
# Validity along steps

An admissible balanced diagram has classes between any two generators and relative gradings:
periodic domains are differences of potentials, so their index is twice their sum at the points
`w`, and balance is the other half.  Moves keep balance, so along a chain of moves through
admissible diagrams every diagram is valid as soon as the first is balanced, as a diagram of a
link in the three-sphere is.
-/

open Set Function Metric HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Link.LinkPointed

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- The circles of a pointed diagram of the three-sphere span. -/
theorem isSpanned_of_isDiagramOf {D : PointedDiagram}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hD : D.IsDiagramOf o) : D.IsSpanned := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  intro c
  obtain ⟨n, m, hnm⟩ := PointedDiagram.IsDiagramOf.degree_eq_sum hD c
  let cA : Fin D.d → C(Circle, D.Surface) :=
    fun i => ⟨D.lower i, D.isCurveFamily_lower.continuous i⟩
  let cB : Fin D.d → C(Circle, D.Surface) :=
    fun i => ⟨D.upper i, D.isCurveFamily_upper.continuous i⟩
  have he : Bruschlinsky.degree c =
      ∑ i, n i • Bruschlinsky.degree (cA i) + ∑ i, m i • Bruschlinsky.degree (cB i) := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective a
    simpa [cA, cB, Bruschlinsky.degree_cls] using hnm u
  rw [he]
  refine add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
  · exact degree_mem_windingSpan (γ := cA i) (D.lower_isSmoothEmbedding i).isEmbedding
      (Or.inl ⟨i, rfl⟩)
  · exact degree_mem_windingSpan (γ := cB i) (D.upper_isSmoothEmbedding i).isEmbedding
      (Or.inr ⟨i, rfl⟩)

end FurtherProofs.RationalSurgery.FloerAnalysis.Link.LinkPointed
