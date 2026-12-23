/-
The boundary edges of a set of triangles and the official boundary of its complex.
-/
import Canon.Lemmas.Links2.Proofs.TriangleSurface.Complex
import Canon.Published2.Pseudomanifold.Boundary

/-!
# The boundary of a set of triangles

The boundary `Canon.TriangleSurface.boundary T` of a finite set `T` of triangles is the set of the
edges that lie in a single triangle. They are the edges of the official boundary
`Published2.Pseudomanifold.boundary` of the two-dimensional complex that the triangles generate, and
this official boundary is the complex that they generate.

## Main statements

* `Published2.Links.TriangleSurface.mem_boundary_complex_iff`: the edges of the boundary.
* `Published2.Links.TriangleSurface.boundary_complex`: the boundary as a complex.
-/

open Finset

namespace Published2.Links.TriangleSurface

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

/-- The edges that are a face of exactly one triangle of the complex are the boundary edges. -/
private theorem existsUnique_iff (hT : ∀ t ∈ T, t.card = 3) {e : Finset α} (he : e.card = 2) :
    (e ∈ complex T ∧ ∃! u, u ∈ complex T ∧ e ⊆ u ∧ u.card = 2 + 1) ↔
      e ∈ Canon.TriangleSurface.boundary T := by
  rw [Canon.TriangleSurface.boundary, mem_filter, mem_complex_iff_mem_edges he,
    Canon.TriangleSurface.degree, card_eq_one_iff_existsUnique]
  refine and_congr_right fun _ => existsUnique_congr fun u => ?_
  rw [mem_filter]
  exact ⟨fun h => ⟨(mem_complex_iff_mem hT three_ne_zero h.2.2).1 h.1, h.2.1⟩, fun h =>
    ⟨(mem_complex_iff_mem hT three_ne_zero (hT u h.1)).2 h.1, h.2, hT u h.1⟩⟩

/-- **The boundary of a set of triangles is the official one**: the complex that the boundary edges
of a set of triangles generate is the official boundary of the complex of the triangles. -/
theorem boundary_complex (hT : ∀ t ∈ T, t.card = 3) :
    Pseudomanifold.boundary (complex T) 2 = complex (Canon.TriangleSurface.boundary T) := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨e, he, hse, he2, h⟩
    exact ⟨e, (existsUnique_iff hT he2).1 ⟨he, h⟩, hse⟩
  · rintro ⟨e, he, hse⟩
    have he2 := (Canon.TriangleSurface.mem_edges.1 (mem_filter.1 he).1).1
    have h := (existsUnique_iff hT he2).2 he
    exact ⟨e, h.1, hse, he2, h.2⟩

/-- The edges of the official boundary of the complex of a set of triangles are the boundary edges
of the set. -/
theorem mem_boundary_complex_iff (hT : ∀ t ∈ T, t.card = 3) {e : Finset α} (he : e.card = 2) :
    e ∈ Pseudomanifold.boundary (complex T) 2 ↔ e ∈ Canon.TriangleSurface.boundary T := by
  rw [boundary_complex hT]
  exact mem_complex_iff_mem (fun e he => (Canon.TriangleSurface.mem_edges.1 (mem_filter.1 he).1).1)
    two_ne_zero he

end Published2.Links.TriangleSurface
