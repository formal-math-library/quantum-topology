/-
Triangulations with one tetrahedron and the edges of the triangulation that its edges form.
-/
import Canon.Topology.ThreeManifold.TuraevViro.Coloring
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Triangulations with one tetrahedron

The face `0` of a tetrahedron is glued to its face `1` and the face `2` to the face `3`.

* Folding along the edges `23` and `01` gives the 3-sphere with three edges.
* The rotation of all four vertices gives the lens space `L(4, 1)` with two edges.
-/

namespace Published3.NormalSurface

open Finset TuraevViro

/-- One tetrahedron with the face `0` glued to the face `1` by `p` and the face `2` to the face `3`
by `q`. -/
def oneTetrahedron (p q : Equiv.Perm (Fin 4)) (hp : p 0 = 1) (hq : q 2 = 3) :
    TetrahedralGluing Unit where
  partner f := ((), ![1, 0, 3, 2] f.2)
  vertexMap f := ![p, p⁻¹, q, q⁻¹] f.2
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by
    rintro ⟨-, a⟩
    fin_cases a
    exacts [hp, Equiv.Perm.inv_eq_iff_eq.2 hp.symm, hq, Equiv.Perm.inv_eq_iff_eq.2 hq.symm]
  vertexMap_partner := by
    rintro ⟨-, a⟩
    fin_cases a
    exacts [rfl, (inv_inv p).symm, rfl, (inv_inv q).symm]

/-- The 3-sphere: each face is folded onto its partner around their common edge. -/
abbrev foldedSphere : TetrahedralGluing Unit :=
  oneTetrahedron (Equiv.swap 0 1) (Equiv.swap 2 3) (by decide) (by decide)

/-- The lens space `L(4, 1)`: the faces are glued by the rotation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0`. -/
abbrev turnedTetrahedron : TetrahedralGluing Unit :=
  oneTetrahedron (finRotate 4) (finRotate 4) (by decide) (by decide)

instance {τ : Type*} [DecidableEq τ] (g : TetrahedralGluing τ) : DecidableRel g.EdgeGlued :=
  fun _ _ => by unfold TetrahedralGluing.EdgeGlued; infer_instance

/-- The number of edges of tetrahedra that form the same edge of the triangulation as `e`. -/
theorem card_edge_eq {τ : Type*} [Fintype τ] [DecidableEq τ] (g : TetrahedralGluing τ)
    (f : τ × TetrahedronEdge → ℕ) (h : ∀ x y, g.EdgeGlued x y → f x = f y)
    (h' : ∀ x y, f x = f y → x = y ∨ g.EdgeGlued x y ∨ ∃ z, g.EdgeGlued x z ∧ g.EdgeGlued z y)
    (e : τ × TetrahedronEdge) :
    Nat.card {e' // Quot.mk g.EdgeGlued e' = Quot.mk g.EdgeGlued e} = #{e' | f e' = f e} := by
  have key : ∀ x y, Quot.mk g.EdgeGlued x = Quot.mk g.EdgeGlued y ↔ f x = f y := by
    refine fun x y => ⟨fun H => congrArg (Quot.lift f h) H, fun H => ?_⟩
    rcases h' x y H with rfl | H | ⟨z, H, H'⟩
    exacts [rfl, Quot.sound H, (Quot.sound H).trans (Quot.sound H')]
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun e' => key e' e), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- In the folded tetrahedron the edges `01` and `23` each form one edge, the other four edges form
one edge together. -/
theorem card_edge_folded (e : Unit × TetrahedronEdge) :
    Nat.card {e' // Quot.mk foldedSphere.EdgeGlued e' = Quot.mk foldedSphere.EdgeGlued e} =
      if e.2.1 = s(0, 1) ∨ e.2.1 = s(2, 3) then 1 else 4 := by
  rw [card_edge_eq _ (fun e => if e.2.1 = s(0, 1) then 0 else if e.2.1 = s(2, 3) then 1 else 2)
    (by decide +kernel) (by decide +kernel)]
  revert e
  decide +kernel

/-- In the turned tetrahedron the edges `02` and `13` form one edge, and the other four edges form
one edge. -/
theorem card_edge_turned (e : Unit × TetrahedronEdge) :
    Nat.card {e' // Quot.mk turnedTetrahedron.EdgeGlued e' =
        Quot.mk turnedTetrahedron.EdgeGlued e} =
      if e.2.1 = s(0, 2) ∨ e.2.1 = s(1, 3) then 2 else 4 := by
  rw [card_edge_eq _ (fun e => if e.2.1 = s(0, 2) ∨ e.2.1 = s(1, 3) then 0 else 1)
    (by decide +kernel) (by decide +kernel)]
  revert e
  decide +kernel

end Published3.NormalSurface
