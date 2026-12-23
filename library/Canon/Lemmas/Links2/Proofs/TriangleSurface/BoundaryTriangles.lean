import Canon.Lemmas.Links2.Proofs.TriangleSurface.Tetrahedra
import Canon.Lemmas.Port.Combinatorics.TriangleSurface.BoundaryCycles
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryCycles

/-!
# The boundary triangles of a set of tetrahedra

The proofs record a triangulated three-manifold by the finite set of its tetrahedra, each given by
its vertices, and its boundary by the triangles that lie in exactly one tetrahedron. These triangles
generate the boundary of the simplicial complex that the tetrahedra generate.

## Main results

* `Published2.Links.TriangleSurface.generatedBy_boundaryTriangles`: the boundaries agree, with
  `Published2.Links.TriangleSurface.mem_boundaryTriangles_iff` for the single triangles.
* `Published2.Links.TriangleSurface.port_generatedBy_boundaryTriangles`,
  `Published2.Links.TriangleSurface.port_isBoundaryFace_iff`: the same for the copies of these
  notions in `Port.TriangleSurface`.
-/

open Finset

namespace Published2.Links.TriangleSurface

open Published2.Pseudomanifold Published2.SimplicialComplex

variable {α : Type*} [DecidableEq α] {Q : Finset (Finset α)}

/-- For every finite set `Q` of tetrahedra, the triangles of a single tetrahedron, in the sense of
`Canon.TriangleSurface.boundaryTriangles`, are the simplices with three vertices of the boundary of
the three-dimensional complex that `Q` generates. -/
theorem mem_boundaryTriangles_iff (hQ : ∀ q ∈ Q, q.card = 4) {u : Finset α} :
    u ∈ Canon.TriangleSurface.boundaryTriangles Q ↔
      u ∈ boundary (generatedBy (Q : Set (Finset α))) 3 ∧ u.card = 3 := by
  rw [Canon.TriangleSurface.mem_boundaryTriangles, and_comm (a := u.card = 3)]
  refine and_congr_left fun hu => ?_
  rw [mem_boundary_generatedBy (by norm_num) hQ (card_pos.1 (by omega))]
  refine ⟨fun h => ⟨u, hu, subset_rfl, h⟩, fun ⟨t, ht, hut, h⟩ => ?_⟩
  rwa [eq_of_subset_of_card_le hut (by omega)]

/-- **The boundary of a set of tetrahedra agrees with the boundary of its complex**: for every
finite set `Q` of tetrahedra, the triangles `Canon.TriangleSurface.boundaryTriangles Q` generate the
boundary of the three-dimensional complex that `Q` generates. -/
theorem generatedBy_boundaryTriangles (hQ : ∀ q ∈ Q, q.card = 4) :
    generatedBy (Canon.TriangleSurface.boundaryTriangles Q : Set (Finset α)) =
      boundary (generatedBy (Q : Set (Finset α))) 3 := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
  constructor
  · rintro ⟨hs, t, ht, hst⟩
    exact ((boundary _ 3).isRelLowerSet_faces ((mem_boundaryTriangles_iff hQ).1 ht).1).2 hst hs
  · rintro hs
    obtain ⟨t, ht, hst, h⟩ := (mem_boundary_generatedBy (by norm_num) hQ hs.1).1 hs
    exact ⟨hs.1, t, Canon.TriangleSurface.mem_boundaryTriangles.2 ⟨ht, h⟩, hst⟩

/-- For every finite set `Q` of tetrahedra, the triangles `Port.TriangleSurface.boundaryTriangles Q`
generate the boundary of the three-dimensional complex that `Q` generates. -/
theorem port_generatedBy_boundaryTriangles (hQ : ∀ q ∈ Q, q.card = 4) :
    generatedBy (Port.TriangleSurface.boundaryTriangles Q : Set (Finset α)) =
      boundary (generatedBy (Q : Set (Finset α))) 3 :=
  generatedBy_boundaryTriangles hQ

/-- For every finite set `Q` of tetrahedra, a nonempty set `c` lies in a triangle of exactly one
tetrahedron, in the sense of `Port.TriangleSurface.IsBoundaryFace`, exactly when it is a simplex of
the boundary of the three-dimensional complex that `Q` generates. -/
theorem port_isBoundaryFace_iff (hQ : ∀ q ∈ Q, q.card = 4) {c : Finset α} (hc : c.Nonempty) :
    Port.TriangleSurface.IsBoundaryFace Q c ↔
      c ∈ boundary (generatedBy (Q : Set (Finset α))) 3 :=
  isBoundaryFace_iff hQ hc

end Published2.Links.TriangleSurface
