/-
Closed Kirby diagrams: closed manifolds and the three moves.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Presentation
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.Discs
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.Moves
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.Existence

/-!
# Closed diagrams

A diagram that presents a closed manifold is closed, every closed manifold has such a diagram,
and the three moves keep diagrams closed.

## Main results

* `HandleCalculus.isClosed_of_presents`: diagrams of closed manifolds are closed.
* `HandleCalculus.exists_isClosed_presents`: closed manifolds have closed diagrams.
* `HandleCalculus.isClosed_iff_of_move`: the moves keep diagrams closed.
-/

noncomputable section

open scoped Manifold ContDiff

namespace HandleCalculus

variable {D D' : KirbyDiagram}

/-- A diagram is closed when surgery on its link is a sum of copies of `S¹ × S²`. -/
theorem isClosed_iff_exists_isHandleSurgery :
    D.IsClosed ↔ ∃ k, IsHandleSurgery k D.link := by
  refine ⟨exists_isHandleSurgery_of_isClosed, fun ⟨k, hk⟩ => ?_⟩
  obtain ⟨W, hW, hb⟩ := D.exists_handlebody_boundary
  exact isClosed_of_isHandleSurgery hW hb hk

/-- **The moves keep diagrams closed.** -/
theorem isClosed_iff_of_move
    (h : D.IsSlide D' ∨ D.IsCancellingPair D' ∨ D.IsUnknotAddition D') :
    D.IsClosed ↔ D'.IsClosed := by
  simp only [isClosed_iff_exists_isHandleSurgery]
  exact exists_isHandleSurgery_iff_of_move h

/-- **A diagram of a closed manifold is closed.** -/
theorem isClosed_of_presents {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) 1 M]
    {o : Manifold.Orientation (𝓡 4) M} (h : D.Presents M o) : D.IsClosed :=
  isClosed_iff_exists_isHandleSurgery.2 (exists_isHandleSurgery_of_presents h)

/-- **A closed manifold has a closed diagram.** -/
theorem exists_isClosed_presents {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (o : Manifold.Orientation (𝓡 4) M) :
    ∃ D : KirbyDiagram, D.IsClosed ∧ D.Presents M o := by
  obtain ⟨n, L, d, h⟩ := Kirby.exists_isDottedPresentation o
  have hdot : ∀ i ∈ d, L.framing i = 0 := by
    obtain ⟨-, T, c, ε, -, -, -, -, hd, -⟩ := h
    exact fun i hi => (hd i hi).1
  let D : KirbyDiagram := ⟨n, L, d, hdot, exists_discs_of_isDottedPresentation h⟩
  have hD : D.Presents M o := KirbyDiagram.presents_of_isDottedPresentation h
  exact ⟨D, isClosed_of_presents hD, hD⟩

end HandleCalculus

end
