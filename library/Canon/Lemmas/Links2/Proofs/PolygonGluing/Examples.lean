/-
Small gluings of polygons as official combinatorial maps.
-/
import Canon.CombinatorialMap.SquareTorus
import Canon.Lemmas.Links2.Proofs.CombinatorialMap.Basic
import Canon.Lemmas.Links2.Proofs.PolygonGluing.CombinatorialMap
import Canon.Other.Proofs.Lemmas.Manifold.PolygonGluingExamples
import Canon.Published2.CombinatorialMap.Dihedron

/-!
# Small gluings of polygons

The proofs glue the sphere from two monogons, from a digon and from two triangles, and the torus
from a square.  Their combinatorial maps are the official dihedra with one and with three vertices,
the official hosohedron with one edge and the official square lattice on the torus with one square,
up to the names of the darts, vertices, edges and faces.

## Main definitions

* `Published2.Links.PolygonGluing.IsSameMap`: two combinatorial maps differ in names only.

## Main results

* `Published2.Links.PolygonGluing.isSameMap_monogons`,
  `Published2.Links.PolygonGluing.isSameMap_digon`,
  `Published2.Links.PolygonGluing.isSameMap_torus`,
  `Published2.Links.PolygonGluing.isSameMap_triangles`.
-/

open Equiv.Perm

namespace Published2.Links.PolygonGluing

open Canon.PolygonGluing.Examples

variable {D V E F D' V' E' F' : Type*} [Finite D] [Finite D']

/-- Two combinatorial maps differ only in the names of their darts, vertices, edges and faces. -/
def IsSameMap (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F') : Prop :=
  ∃ (eD : D ≃ D') (eV : V ≃ V') (eE : E ≃ E') (eF : F ≃ F'), ∀ d,
    M'.rot (eD d) = eD (M.rot d) ∧ M'.flip (eD d) = eD (M.flip d) ∧
      M'.vert (eD d) = eV (M.vert d) ∧ M'.edge (eD d) = eE (M.edge d) ∧
        M'.face (eD d) = eF (M.face d)

omit [Finite D] [Finite D'] in
/-- A bijection that carries one permutation to another carries the cycles to the cycles. -/
theorem sameCycle_iff_of_comm {s : Equiv.Perm D} {s' : Equiv.Perm D'} {e : D ≃ D'}
    (h : ∀ d, s' (e d) = e (s d)) (d d' : D) : s'.SameCycle (e d) (e d') ↔ s.SameCycle d d' := by
  have hs : s' = e.permCongrHom s := by
    ext1 x
    obtain ⟨d, rfl⟩ := e.surjective x
    simp [h, Equiv.permCongr_apply]
  refine exists_congr fun n => ?_
  rw [hs, ← map_zpow]
  simp [Equiv.permCongr_apply]

/-- Two combinatorial maps are the same up to names when a bijection of the darts respects the
rotation and the involution. -/
theorem isSameMap_of_darts {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
    (e : D ≃ D') (hr : ∀ d, M'.rot (e d) = e (M.rot d)) (hf : ∀ d, M'.flip (e d) = e (M.flip d)) :
    IsSameMap M M' := by
  have hw : ∀ d, (M'.rot⁻¹ * M'.flip) (e d) = e ((M.rot⁻¹ * M.flip) d) := fun d => by
    rw [mul_apply, mul_apply, hf, Equiv.Perm.inv_eq_iff_eq, hr]
    exact congrArg e (M.rot.apply_symm_apply _).symm
  obtain ⟨eV, hV⟩ := CombinatorialMap.exists_equiv_of_eq_iff M.vert_surjective
    (M'.vert_surjective.comp e.surjective) fun d d' =>
      (M.vert_eq_iff d d').trans ((sameCycle_iff_of_comm hr d d').symm.trans
        (M'.vert_eq_iff _ _).symm)
  obtain ⟨eE, hE⟩ := CombinatorialMap.exists_equiv_of_eq_iff M.edge_surjective
    (M'.edge_surjective.comp e.surjective) fun d d' => by
      rw [M.edge_eq_iff, Function.comp_apply, Function.comp_apply, M'.edge_eq_iff, hf,
        e.apply_eq_iff_eq, e.apply_eq_iff_eq]
  obtain ⟨eF, hF⟩ := CombinatorialMap.exists_equiv_of_eq_iff M.face_surjective
    (M'.face_surjective.comp e.surjective) fun d d' =>
      (M.face_eq_iff d d').trans ((sameCycle_iff_of_comm hw d d').symm.trans
        (M'.face_eq_iff _ _).symm)
  exact ⟨e, eV, eE, eF, fun d => ⟨hr d, hf d, (hV d).symm, (hE d).symm, (hF d).symm⟩⟩

/-- The gluing of two monogons of the proofs is the official dihedron with one vertex. -/
theorem isSameMap_monogons :
    IsSameMap (toMap monogons) (Published2.CombinatorialMap.dihedron 1) :=
  isSameMap_of_darts
    { toFun := fun d => (0, d.2)
      invFun := fun d => ((), d.2)
      left_inv := by decide
      right_inv := by decide } (by decide) (by decide)

/-- The digon of the proofs, folded on itself, is the official hosohedron with one edge. -/
theorem isSameMap_digon :
    IsSameMap (toMap digon) (Published2.CombinatorialMap.hosohedron 1) :=
  isSameMap_of_darts
    { toFun := fun d => (0, d.2)
      invFun := fun d => ((), d.2)
      left_inv := by decide
      right_inv := by decide } (by decide) (by decide)

/-- The torus that the proofs glue from a square is the official square lattice on the torus with
one square. -/
theorem isSameMap_torus : IsSameMap (toMap torus) (CombinatorialMapB.squareTorus 1) :=
  isSameMap_of_darts
    { toFun := fun d => (0, 0, bif d.2 then (bif d.1 then 0 else 1) else (bif d.1 then 2 else 3))
      invFun := fun d => (![true, false, true, false] d.2.2, ![true, true, false, false] d.2.2)
      left_inv := by decide
      right_inv := by decide } (by decide) (by decide)

/-- The gluing of two triangles of the proofs is the official dihedron with three vertices. -/
theorem isSameMap_triangles :
    IsSameMap (toMap triangles) (Published2.CombinatorialMap.dihedron 3) :=
  isSameMap_of_darts (show Fin 3 × Bool ≃ Fin 3 × Bool from
    { toFun := fun d => (bif d.2 then d.1 else d.1 + 1, !d.2)
      invFun := fun d => (bif d.2 then d.1 - 1 else d.1, !d.2)
      left_inv := by decide
      right_inv := by decide }) (by decide) (by decide)

end Published2.Links.PolygonGluing
