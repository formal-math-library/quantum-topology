import Canon.Lemmas.Links2.Proofs.TetrahedralGluing.Vertices
import Canon.Lemmas.Topology.TetrahedralGluing.LoopEdges
import Canon.Published2.GluingSkeleton

/-!
# Loop edges of a gluing of tetrahedra

The proofs call two different corners of one tetrahedron a loop pair at a vertex if both become this
vertex in the glued space.  Officially the edges of the tetrahedra are the edges of a graph, the
1-skeleton of the triangulation, and the edge between the two corners is a loop of it.

## Main results

* `Published2.Links.GluingCells.isLoopPair_iff`: loop pairs are the pairs of corners whose edge is a
  loop of the 1-skeleton.
-/

namespace Published2.Links.GluingCells

open EdgeDegree GluingSkeleton

variable {τ : Type} (K : TetrahedralGluing τ)

/-- Two corners of a tetrahedron are a loop pair at the vertex that is the class of the corner `c`
exactly when they are different and the edge between them is a loop of the 1-skeleton at the point
of the glued space that `c` becomes.  This holds for every gluing. -/
theorem isLoopPair_cornerClass_iff (c : τ × Fin 4) (x : τ × Fin 4 × Fin 4) :
    K.IsLoopPair (K.cornerClass c) x ↔ x.2.1 ≠ x.2.2 ∧
      (skeleton K).IsLoopAt (simplex K x.1 {x.2.1, x.2.2}) (K.vertex c.1 c.2) := by
  rw [TetrahedralGluing.IsLoopPair, cornerClass_eq_iff, cornerClass_eq_iff, ← and_assoc, and_comm]
  refine and_congr_right fun hx => ?_
  have h : (skeleton K).IsLink (simplex K x.1 {x.2.1, x.2.2}) (K.vertex x.1 x.2.1)
      (K.vertex x.1 x.2.2) := ⟨x.1, x.2.1, x.2.2, hx, rfl, rfl, rfl⟩
  rw [← Graph.isLink_self_iff, h.isLink_iff, or_self]

/-- Two corners of a tetrahedron are a loop pair at a vertex in the sense of the proofs exactly when
they are different and the edge between them is a loop of the 1-skeleton at the same vertex of the
glued space.  A class of pairs of corners at which there is a loop pair is the class of a corner. -/
theorem isLoopPair_iff (w : K.EndPair) (x : τ × Fin 4 × Fin 4) :
    K.IsLoopPair w x ↔ x.2.1 ≠ x.2.2 ∧ ∃ c : τ × Fin 4, K.cornerClass c = w ∧
      (skeleton K).IsLoopAt (simplex K x.1 {x.2.1, x.2.2}) (K.vertex c.1 c.2) := by
  constructor
  · intro h
    have hw := h.1
    subst hw
    exact ⟨h.2.2, _, rfl, ((isLoopPair_cornerClass_iff K _ x).1 h).2⟩
  · rintro ⟨hx, c, rfl, h⟩
    exact (isLoopPair_cornerClass_iff K c x).2 ⟨hx, h⟩

end Published2.Links.GluingCells
