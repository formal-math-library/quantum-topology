import Canon.Diagram.Circle
import Canon.Lemmas.ColoredJones.Tail.BandArcs

/-!
# The arcs of an oriented diagram, sorted by their components

The proofs about the tails of coloured Jones polynomials record an arc of an oriented diagram by the
component on which it lies and by the dart at which it leaves a crossing.  These are exactly the
official arcs `Diagram.PD.Edge` between crossings; the official arcs also contain the components
without crossings.
-/

namespace Published3.Links.DiagramArc

open Diagram

variable (D : PD) (o : D.Orientation)

/-- The official arc of an arc of the proofs: the arc through its dart. -/
def toEdge (a : D.DiagramArc o) : D.Edge :=
  D.edgeOf a.2.1

/-- An official arc is determined by the dart at which it leaves a crossing. -/
theorem toEdge_injective : Function.Injective (toEdge D o) := fun a b h => by
  rcases Quotient.exact (Sum.inl_injective h) with h | h
  · exact D.diagramArc_ext o h.symm
  · have h' := o.out_edge a.2.1
    rw [← h, a.2.2.1, b.2.2.1] at h'
    exact absurd h' (by decide)

/-- The arcs of the proofs are the official arcs that are no components without crossings. -/
theorem range_toEdge : Set.range (toEdge D o) = (Set.range Sum.inr)ᶜ := by
  ext e
  rcases e with q | i
  · induction q using Quotient.inductionOn with | _ d
    refine ⟨fun _ ⟨i, hi⟩ => Sum.inr_ne_inl hi, fun _ => ?_⟩
    by_cases hd : o.out d = true
    · exact ⟨⟨_, d, hd, rfl⟩, rfl⟩
    · refine ⟨⟨_, D.edge d, by simp [o.out_edge, hd], rfl⟩, congrArg Sum.inl (Quotient.sound ?_)⟩
      exact Or.inr (D.edge_edge d).symm
  · exact ⟨fun ⟨a, ha⟩ => absurd ha Sum.inl_ne_inr, fun h => absurd ⟨i, rfl⟩ h⟩

/-- **The arcs of a diagram.** The official arcs of a diagram are the arcs of the proofs together
with the components without crossings: the map that takes an arc of the proofs to the official arc
through its dart, and a component without crossings to the official arc that it is, is bijective. -/
theorem sumElim_toEdge_bijective :
    Function.Bijective (Sum.elim (toEdge D o) Sum.inr : D.DiagramArc o ⊕ Fin D.loops → D.Edge) := by
  refine ⟨(toEdge_injective D o).sumElim Sum.inr_injective fun a i => Sum.inl_ne_inr, fun e => ?_⟩
  by_cases he : e ∈ Set.range (Sum.inr : Fin D.loops → D.Edge)
  · obtain ⟨i, rfl⟩ := he
    exact ⟨Sum.inr i, rfl⟩
  · obtain ⟨a, rfl⟩ := (range_toEdge D o).ge he
    exact ⟨Sum.inl a, rfl⟩

/-- In a diagram in which every component has a crossing, the arcs of the proofs are the official
arcs. -/
theorem toEdge_bijective (h : D.loops = 0) : Function.Bijective (toEdge D o) := by
  refine ⟨toEdge_injective D o, fun e => (range_toEdge D o).ge ?_⟩
  rintro ⟨i, -⟩
  exact (h ▸ i).elim0

end Published3.Links.DiagramArc
