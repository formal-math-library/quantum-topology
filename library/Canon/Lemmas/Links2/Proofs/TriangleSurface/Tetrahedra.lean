import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Surface
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Tetrahedra
import Canon.Published2.Pseudomanifold.Boundary
import Canon.Published2.SimplicialComplex.Generated

/-!
# Simplices and boundary of a set of tetrahedra

The proofs record a triangulated three-manifold by the finite set of its tetrahedra, each given by
its vertices. Its simplices are those of the simplicial complex that the tetrahedra generate, and
its boundary triangles, boundary edges and boundary vertices are the simplices of the boundary of
that complex.

## Main results

* `Published2.Links.TriangleSurface.coe_simplices`: the simplices agree.
* `Published2.Links.TriangleSurface.mem_boundary_generatedBy`: the boundary of the complex that sets
  with `n + 1` elements generate.
* `Published2.Links.TriangleSurface.isBoundaryFace_iff`: boundary faces agree.
* `Published2.Links.TriangleSurface.isBoundaryTriangle_iff`,
  `Published2.Links.TriangleSurface.isBoundaryEdge_iff`: the same for `Canon.TetraComplex`.
-/

open Finset

namespace Published2.Links.TriangleSurface

open Published2.Pseudomanifold Published2.SimplicialComplex

variable {α : Type*} [DecidableEq α] {Q : Finset (Finset α)} {c : Finset α}

/-- For every finite set `Q` of finite sets the simplices `Canon.TriangleSurface.simplices Q` are
the simplices of the complex that `Q` generates. -/
theorem coe_simplices (Q : Finset (Finset α)) :
    (Canon.TriangleSurface.simplices Q : Set (Finset α)) =
      (generatedBy (Q : Set (Finset α))).faces :=
  Set.ext fun _ => mem_coe.trans Canon.TriangleSurface.mem_simplices

/-- Let `n` be positive and let every member of `Q` have `n + 1` elements. A nonempty set lies in
the boundary of the complex that `Q` generates exactly when it lies in a set of `n` elements that
lies in exactly one member of `Q`. -/
theorem mem_boundary_generatedBy {n : ℕ} (hn : n ≠ 0) (hQ : ∀ q ∈ Q, q.card = n + 1)
    (hc : c.Nonempty) :
    c ∈ boundary (generatedBy (Q : Set (Finset α))) n ↔
      ∃ u, u.card = n ∧ c ⊆ u ∧ Canon.TriangleSurface.degree Q u = 1 := by
  have hmem : ∀ u : Finset α,
      (u ∈ generatedBy (Q : Set (Finset α)) ∧ u.card = n + 1) ↔ u ∈ Q := by
    refine fun u => ⟨fun ⟨⟨_, q, hq, huq⟩, hu⟩ => ?_, fun hu =>
      ⟨⟨card_pos.1 (by rw [hQ u hu]; omega), u, hu, subset_rfl⟩, hQ u hu⟩⟩
    rwa [eq_of_subset_of_card_le huq (by rw [hQ q hq, hu])]
  have hdeg : ∀ t : Finset α, Canon.TriangleSurface.degree Q t = 1 ↔
      ∃! u, u ∈ generatedBy (Q : Set (Finset α)) ∧ t ⊆ u ∧ u.card = n + 1 := by
    intro t
    rw [Canon.TriangleSurface.degree, card_eq_one_iff_existsUnique]
    refine existsUnique_congr fun u => ?_
    rw [mem_filter, ← hmem u]
    tauto
  constructor
  · rintro ⟨-, t, -, hct, ht, h⟩
    exact ⟨t, ht, hct, (hdeg t).2 h⟩
  · rintro ⟨t, ht, hct, h⟩
    obtain ⟨u, ⟨hu, htu, -⟩, -⟩ := (hdeg t).1 h
    exact ⟨hc, t, (generatedBy _).isRelLowerSet_faces hu |>.2 htu (card_pos.1 (by omega)), hct, ht,
      (hdeg t).1 h⟩

/-- For every finite set `Q` of tetrahedra, a nonempty set `c` lies in a triangle of exactly one
tetrahedron, in the sense of `Canon.TriangleSurface.IsBoundaryFace`, exactly when it is a simplex of
the boundary of the three-dimensional complex that `Q` generates. -/
theorem isBoundaryFace_iff (hQ : ∀ q ∈ Q, q.card = 4) (hc : c.Nonempty) :
    Canon.TriangleSurface.IsBoundaryFace Q c ↔
      c ∈ boundary (generatedBy (Q : Set (Finset α))) 3 :=
  (mem_boundary_generatedBy (by norm_num) hQ hc).symm

section TetraComplex

variable {V : Type*} [LinearOrder V] (K : Canon.TetraComplex V)

/-- The boundary triangles `Canon.TetraComplex.IsBoundaryTriangle` of a complex of tetrahedra are
the simplices with three vertices of its boundary. -/
theorem isBoundaryTriangle_iff (F : Finset V) :
    K.IsBoundaryTriangle F ↔
      F ∈ boundary (generatedBy (K.tets : Set (Finset V))) 3 ∧ F.card = 3 := by
  constructor
  · rintro ⟨hF, h⟩
    obtain ⟨-, -, -, h3⟩ := K.mem_triangles.1 hF
    exact ⟨(mem_boundary_generatedBy (by norm_num) K.card_of_mem (card_pos.1 (by omega))).2
      ⟨F, h3, subset_rfl, h⟩, h3⟩
  · rintro ⟨hF, h3⟩
    obtain ⟨u, hu, hFu, h⟩ := (mem_boundary_generatedBy (by norm_num) K.card_of_mem hF.1).1 hF
    obtain rfl := eq_of_subset_of_card_le hFu (by omega)
    obtain ⟨s, hs⟩ := card_pos.1 (h.symm ▸ one_pos : 0 < Canon.TriangleSurface.degree K.tets F)
    exact ⟨K.mem_triangles.2 ⟨s, (mem_filter.1 hs).1, (mem_filter.1 hs).2, h3⟩, h⟩

/-- A nonempty set of vertices of a complex of tetrahedra, such as an edge, lies in a boundary
triangle, in the sense of `Canon.TetraComplex.IsBoundaryEdge`, exactly when it is a simplex of the
boundary. -/
theorem isBoundaryEdge_iff {e : Finset V} (he : e.Nonempty) :
    K.IsBoundaryEdge e ↔ e ∈ boundary (generatedBy (K.tets : Set (Finset V))) 3 := by
  constructor
  · rintro ⟨F, hF, hb⟩
    exact (boundary _ 3).isRelLowerSet_faces ((isBoundaryTriangle_iff K F).1 hb).1 |>.2
      (mem_filter.1 hF).2 he
  · intro h
    obtain ⟨u, hu, heu, hd⟩ := (mem_boundary_generatedBy (by norm_num) K.card_of_mem he).1 h
    have hb : K.IsBoundaryTriangle u := (isBoundaryTriangle_iff K u).2
      ⟨(mem_boundary_generatedBy (by norm_num) K.card_of_mem (card_pos.1 (by omega))).2
        ⟨u, hu, subset_rfl, hd⟩, hu⟩
    exact ⟨u, mem_filter.2 ⟨hb.1, heu⟩, hb⟩

end TetraComplex

end Published2.Links.TriangleSurface
