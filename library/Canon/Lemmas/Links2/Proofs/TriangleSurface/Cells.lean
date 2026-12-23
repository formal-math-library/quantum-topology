/-
The cut through a tetrahedron is part of the triangulation of a product of simplices.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Frontier
import Canon.Published2.ProductTriangulation
import Canon.Published2.SimplicialComplex.Generated

/-!
# The triangles of the cut through a tetrahedron

A set of vertices cuts a tetrahedron in the product of two of its faces, the face on the vertices in
the set and the face on the others.  The triangles into which the proofs divide the cut are those of
the official triangulation of this product.

## Main results

* `Published2.Links.TriangleSurface.mem_cells_iff`: the triangles agree.
-/

open Finset
open Published2.SimplicialComplex (generatedBy)

namespace Published2.Links.TriangleSurface

variable {α : Type*} [LinearOrder α]

/-- A set of pairs is monotone in the sense of `Canon.TriangleSurface.IsMonotone` exactly when it is
a chain for the order by both coordinates. -/
theorem isMonotone_iff {X : Finset (α × α)} :
    Canon.TriangleSurface.IsMonotone X ↔ IsChain (· ≤ ·) (X : Set (α × α)) := by
  constructor
  · intro h p hp q hq _
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hlt
    · exact Or.inl ⟨hlt.le, h p hp q hq hlt⟩
    · exact (le_total p.2 q.2).imp (fun h => ⟨heq.le, h⟩) fun h => ⟨heq.ge, h⟩
    · exact Or.inr ⟨hlt.le, h q hq p hp hlt⟩
  · intro h p hp q hq hlt
    rcases h.total hp hq with h | h
    · exact h.2
    · exact absurd h.1 hlt.not_ge

/-- **The triangles of a cut agree.**  For every set `A` of vertices and every simplex `q`, such as
a tetrahedron, the triangles `Canon.TriangleSurface.cells A q` of the cut are the triangles of the
triangulation of the product of two simplices: of the face of `q` on its vertices in `A` and of the
face of `q` on the others. -/
theorem mem_cells_iff (A q : Finset α) (Y : Finset (α × α)) :
    Y ∈ Canon.TriangleSurface.cells A q ↔
      Y ∈ productTriangulation (generatedBy {q ∩ A}) (generatedBy {q \ A}) ∧ Y.card = 3 := by
  rw [Canon.TriangleSurface.cells, mem_filter, mem_powersetCard, isMonotone_iff]
  change _ ↔ (_ ∧ (_ ∧ _) ∧ _ ∧ _) ∧ _
  simp only [Set.mem_singleton_iff, exists_eq_left, image_nonempty, Canon.TriangleSurface.grid]
  constructor
  · rintro ⟨⟨h1, h3⟩, h2⟩
    have hY : Y.Nonempty := card_pos.1 (by omega)
    exact ⟨⟨h2, ⟨hY, image_subset_iff.2 fun p hp => (mem_product.1 (h1 hp)).1⟩, hY,
      image_subset_iff.2 fun p hp => (mem_product.1 (h1 hp)).2⟩, h3⟩
  · rintro ⟨⟨h2, ⟨-, h4⟩, -, h5⟩, h3⟩
    exact ⟨⟨fun p hp => mem_product.2 ⟨h4 (mem_image_of_mem _ hp), h5 (mem_image_of_mem _ hp)⟩, h3⟩,
      h2⟩

end Published2.Links.TriangleSurface
