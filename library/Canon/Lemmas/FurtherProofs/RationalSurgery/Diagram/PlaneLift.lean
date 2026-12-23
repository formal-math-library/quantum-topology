/-
Every plane diagram is the vertical projection of a link.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Knot.Isotopy

/-!
# The link of a plane diagram

Every plane diagram is the vertical projection of a parametrized link in `ℝ³`: the crossings are
finite in number, so there are smooth periodic height functions on the circles that take the value
`1` at the overcrossings and `0` at the undercrossings, and the curves of the diagram lifted by
these heights form a link.  Together with the uniqueness of such a link up to isotopy this shows
that a plane diagram is a diagram of exactly one isotopy class of links.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- A diagram of a link is a diagram of every link isotopic to it. -/
theorem IsDiagramOf.of_isotopic {D : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsDiagramOf L) (hL : L.IsotopicB L') : D.IsDiagramOf L' := by
  obtain ⟨L₁, h1, h2⟩ := h
  exact ⟨L₁, hL.symm.trans h1, h2⟩

end PlaneDiagram

end FurtherProofs.RationalSurgery.Diagram
