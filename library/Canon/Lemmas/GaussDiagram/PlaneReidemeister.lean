/-
Reidemeister moves on plane diagrams, read on Gauss diagrams.
-/
import Canon.GaussDiagram.Realizable
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Lemmas.GaussDiagram.FirstMove
import Canon.Lemmas.GaussDiagram.PlaneIsotopy
import Canon.Lemmas.GaussDiagram.SecondMove
import Canon.Lemmas.GaussDiagram.TriangleMove

/-!
# Reidemeister moves, from plane diagrams to Gauss diagrams  It proves that plane diagrams related by isotopies of the plane and
Reidemeister moves have Gauss diagrams related by Reidemeister moves on Gauss diagrams, through
Gauss diagrams of plane diagrams only, and that so have the diagrams of two isotopic links in
`ℝ³`.

## Main results

* `Diagram.PlaneDiagram.IsReidemeisterMove.step_or_step`: a Reidemeister move between two plane
  diagrams is a Reidemeister move between their Gauss diagrams, in one of the two directions.
* `Diagram.PlaneDiagram.ReidemeisterEquivalent.realizableEquiv`: a chain of isotopies of the
  plane and Reidemeister moves between two plane diagrams gives a chain of renumberings and
  Reidemeister moves between their Gauss diagrams, all of whose diagrams are realizable.
* `Diagram.realizableEquiv_of_isotopic`: the same for the diagrams of two isotopic links in `ℝ³`.
-/

open scoped Manifold

namespace Diagram

namespace PlaneDiagram

open GaussDiagramB

variable {n : ℕ}

/-- A Reidemeister move between two plane diagrams is a Reidemeister move between their Gauss
diagrams, in one of the two directions: towards the diagram with more crossings for the first and
the second move. -/
theorem IsReidemeisterMove.step_or_step {D D' : PlaneDiagram n} (h : D.IsReidemeisterMove D')
    {G G' : GaussDiagramB n} (hG : D.HasGaussDiagram G) (hG' : D'.HasGaussDiagram G') :
    VirtualEquiv.Step G G' ∨ VirtualEquiv.Step G' G := by
  rcases h with (⟨c, r, i, a, b, s, t, h⟩ | ⟨c, r, i, a, b, s, t, h⟩) |
    (⟨c, r, i, j, a, b, a', b', p, q, h⟩ | ⟨c, r, i, j, a, b, a', b', p, q, h⟩) |
    ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
  · exact Or.inl (Or.inr (Or.inl (h.isOmega1Move hG hG')))
  · exact Or.inr (Or.inr (Or.inl (h.isOmega1Move hG' hG)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (h.isOmega2Move hG hG'))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h.isOmega2Move hG' hG))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (h.isOmega3Move hG hG'))))

/-- Plane diagrams related by isotopies of the plane and Reidemeister moves have Gauss diagrams
joined by a chain of renumberings and Reidemeister moves on Gauss diagrams that goes only through
realizable Gauss diagrams: the Gauss diagrams of the plane diagrams of the chain. -/
theorem ReidemeisterEquivalent.realizableEquiv {D D' : PlaneDiagram n}
    (h : D.ReidemeisterEquivalent D') {G G' : GaussDiagramB n} (hG : D.HasGaussDiagram G)
    (hG' : D'.HasGaussDiagram G') : G.RealizableEquiv G' := by
  refine ⟨⟨D, hG⟩, ⟨D', hG'⟩, ?_⟩
  unfold ReidemeisterEquivalent at h
  induction h generalizing G G' with
  | rel E E' hEE' =>
    rcases hEE' with hiso | hmove
    · exact Relation.EqvGen.rel _ _ ⟨⟨E, hG⟩, ⟨E', hG'⟩, Or.inl (hiso.iso hG hG')⟩
    · rcases hmove.step_or_step hG hG' with hstep | hstep
      · exact Relation.EqvGen.rel _ _ ⟨⟨E, hG⟩, ⟨E', hG'⟩, hstep⟩
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨⟨E', hG'⟩, ⟨E, hG⟩, hstep⟩)
  | refl E =>
    exact Relation.EqvGen.rel _ _
      ⟨⟨E, hG⟩, ⟨E, hG'⟩, Or.inl ((PlaneIsotopic.refl E).iso hG hG')⟩
  | symm E E' _ ih => exact Relation.EqvGen.symm _ _ (ih hG' hG)
  | trans E E' E'' _ _ ih₁ ih₂ =>
    obtain ⟨G₁, ends, θ, hG₁⟩ :=
      E'.exists_gaussDiagram fun i s _ _ => E'.localWrithe (E' i s) = 1
    have hG₁ : E'.HasGaussDiagram G₁ := ⟨ends, θ, hG₁⟩
    exact Relation.EqvGen.trans _ _ _ (ih₁ hG hG₁) (ih₂ hG₁ hG')

end PlaneDiagram

variable {n : ℕ}

/-- **Isotopic links have Gauss diagrams related by Reidemeister moves through realizable
diagrams.**  Gauss diagrams of the vertical projections of two isotopic links in `ℝ³` are joined
by a chain of renumberings and Reidemeister moves on Gauss diagrams that goes only through
realizable Gauss diagrams. -/
theorem realizableEquiv_of_isotopic
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') {D D' : PlaneDiagram n} (hD : D.IsProjectionOf L)
    (hD' : D'.IsProjectionOf L') {G G' : GaussDiagramB n} (hG : D.HasGaussDiagram G)
    (hG' : D'.HasGaussDiagram G') : G.RealizableEquiv G' :=
  (orientedReidemeisterEquivalent_of_isotopic hD hD' h).toReidemeisterEquivalent.realizableEquiv
    hG hG'

end Diagram
