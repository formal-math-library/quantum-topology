/-
Unions of cells and their Euler characteristics, in the proofs and officially.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Canon.Published2.Subcomplex
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.EulerChar

/-!
# Subcomplexes of a simplicial complex

The proofs call a part of the space of a simplicial complex a union of cells if it contains each
closed simplex whose open simplex it meets, and count the simplices in a set with signs.  The unions
of cells are the underlying spaces of subcomplexes, and the count is the Euler characteristic of the
official subcomplex of the simplices in the set.

## Main results

* `Published2.Links.Subcomplex.isCellUnion_iff`
* `Published2.Links.Subcomplex.cellEulerSum_eq_eulerChar`
-/

open Geometry Set

namespace Published2.Links.Subcomplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

/-- For every simplicial complex `K`, finite or not, a set is a union of cells of `K` in the sense
of the proofs exactly when it is the underlying space of a subcomplex of `K`. -/
theorem isCellUnion_iff (A : Set E) :
    Canon.IsCellUnion K A ↔ Published2.Subcomplex.IsSubcomplexSpace K A := by
  constructor
  · refine fun h => ⟨Published2.Subcomplex.simplicesIn K A, fun s hs => hs.1, ?_⟩
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact hs.2 hxs
    · obtain ⟨s, hs, hxs⟩ := Canon.exists_face_mem_openFace K (h.subset hx)
      exact SimplicialComplex.mem_space_iff.2 ⟨s, ⟨hs, h.convexHull_subset s hs ⟨x, hxs, hx⟩⟩,
        Canon.openFace_subset_convexHull s hxs⟩
  · rintro ⟨L, hL, rfl⟩
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact SimplicialComplex.mem_space_iff.2 ⟨s, hL hs, hxs⟩
    · rintro s hs ⟨x, hxs, hx⟩
      obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
      exact L.convexHull_subset_space (L.down_closed ht
        (Canon.face_subset_of_mem hs (hL ht) hxs hxt) (K.nonempty_of_mem_faces hs))

/-- For every finite simplicial complex `K` and every set `A` the signed count of the simplices of
`K` that lie in `A` is the Euler characteristic of the subcomplex of these simplices. -/
theorem cellEulerSum_eq_eulerChar (hK : K.faces.Finite) (A : Set E) :
    Canon.cellEulerSum hK A = (Published2.Subcomplex.simplicesIn K A).eulerChar := by
  have hA : (Published2.Subcomplex.simplicesIn K A).faces.Finite := hK.subset fun _ hs => hs.1
  rw [SimplicialComplex.eulerChar_eq_sum _ hA, Canon.cellEulerSum]
  refine Finset.sum_congr (Finset.ext fun s => ?_) fun s hs => ?_
  · simp [Published2.Subcomplex.simplicesIn]
  · have := (K.nonempty_of_mem_faces (hA.mem_toFinset.1 hs).1).card_pos
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt this
    rw [hc, show 0 + c + 1 - 1 = c by omega, show 0 + c + 1 + 1 = c + 2 by omega, pow_add]
    norm_num

end Published2.Links.Subcomplex
