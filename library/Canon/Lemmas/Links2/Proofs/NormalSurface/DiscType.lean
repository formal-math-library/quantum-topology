import Canon.Other.Proofs.Manifold.NormalSurface
import Canon.Published2.NormalSurface.Coordinates

/-!
# Normal disc types of a triangulated space

The proofs about normal surfaces in a triangulated three-manifold count elementary discs by their
types and read off the arcs that the discs leave on a triangle. Types and numbers of arcs are the
official ones of the simplicial complex of the triangulation.

## Main results

* `range_normalDiscType`, `arcCount_eq_cornerArcs`.
-/

open Finset

namespace Published2.Links.NormalSurface

variable {M : Type*} [TopologicalSpace M] (T : Canon.Triangulation M)

/-- The disc types of a triangulated space, as the proofs define them, are the pairs of a
tetrahedron and one of its official disc types. -/
theorem range_normalDiscType : Set.range (Subtype.val : T.NormalDiscType → _) =
    {p | p.1 ∈ T.simplicesOfDim 3 ∧ p.2 ∈ NormalSurface.discTypes p.1} := by
  ext p
  simp [NormalSurface.discTypes]

/-- For disc numbers in any commutative monoid, a tetrahedron `s`, and a corner `a` of a triangle
`F`, the number of arcs at the corner that the proofs use is the official one. -/
theorem arcCount_eq_cornerArcs {R : Type*} [AddCommMonoid R]
    (x : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → R)
    {s F : Finset (Fin T.numVertices)} (hs : s ∈ T.simplicesOfDim 3) {a : Fin T.numVertices}
    (ha : a ∈ F) :
    T.arcCount (fun d => x d.tetrahedron d.part) s F a = NormalSurface.cornerArcs (x s) s F a := by
  have h (P : Finset (Fin T.numVertices)) : P ∩ F = F.erase a ↔ F \ P = {a} := by
    rw [← sdiff_singleton_eq_erase, inter_comm]
    constructor
    · intro h
      rw [← sdiff_inter_self_left, h, Finset.sdiff_sdiff_eq_self (singleton_subset_iff.2 ha)]
    · intro h
      rw [← h, sdiff_sdiff_right_self, inf_eq_inter]
  have hd (d : T.NormalDiscType) : d.part ∈ NormalSurface.discTypes d.tetrahedron :=
    ((Set.ext_iff.1 (range_normalDiscType T) d.1).1 ⟨d, rfl⟩).2
  refine sum_bij (fun d _ => d.part) (fun d hd' => ?_) (fun d h1 d' h2 h => ?_)
    (fun P hP => ?_) fun d hd' => ?_
  · obtain ⟨-, rfl, h'⟩ := mem_filter.1 hd'
    exact mem_filter.2 ⟨hd d, h'.imp_right (h _).1⟩
  · exact Subtype.ext (Prod.ext ((mem_filter.1 h1).2.1.trans (mem_filter.1 h2).2.1.symm) h)
  · obtain ⟨hP, h'⟩ := mem_filter.1 hP
    obtain ⟨⟨_, hd'⟩, rfl⟩ := (Set.ext_iff.1 (range_normalDiscType T) (s, P)).2 ⟨hs, hP⟩
    exact ⟨⟨_, hd'⟩, mem_filter.2 ⟨mem_univ _, rfl, h'.imp_right (h P).2⟩, rfl⟩
  · rw [(mem_filter.1 hd').2.1]

end Published2.Links.NormalSurface
