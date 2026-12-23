/-
The face turn of a cyclic order of signed letters and the face permutation of a ribbon graph.
-/
import Canon.Lemmas.Links2.CombinatorialMap.Edge
import Canon.Other.Proofs.Lemmas.GroupTheory.CyclicOrderWords

/-!
# The face turn of a cyclic order

A cyclic order of the signed letters `(a, ±)`, as of the glued sides round a polygon, is given in
the proofs by the permutation `N` that goes one step on. Its face turn `Canon.CyclicOrder.faceTurn`
takes a letter to the reversed letter and goes one step on from there.

The signed letters are the darts of a ribbon graph: the two signs of a letter are the two darts of
an edge, and the order read backwards is the rotation at the vertices. The official face permutation
`CombinatorialMap.facePerm` of this ribbon graph is the face turn, and every ribbon graph arises in
this way, up to the names of its darts.

## Main definitions

* `Published2.Links.CyclicOrder.toRibbonGraph`: the ribbon graph of a cyclic order.

## Main results

* `Published2.Links.CyclicOrder.faceTurn_eq_facePerm`: the face turn is the face permutation.
* `Published2.Links.CyclicOrder.permCongr_faceTurn`: renaming the letters renames the face turn, so
  the letters may come from any finite type.
* `Published2.Links.CyclicOrder.exists_permCongr_facePerm`: the face permutation of every ribbon
  graph is a face turn.
-/

open Equiv
open Canon.CyclicOrder (faceTurn faceTurn_apply)

namespace Published2.Links.CyclicOrder

/-- The ribbon graph of a cyclic order `N` of the signed letters: the darts are the signed letters,
the other dart of an edge is the letter with the other sign, and the rotation takes a letter to the
one before it in the order. -/
def toRibbonGraph {α : Type} [Fintype α] [DecidableEq α] (N : Perm (α × Bool)) :
    CombinatorialMap where
  H := α × Bool
  rot := N.symm
  opp := (Equiv.refl α).prodCongr Bool.involutive_not.toPerm
  opp_opp := by rintro ⟨a, b⟩; simp
  opp_ne := by rintro ⟨a, b⟩; simp

/-- **The face turn of a cyclic order is the face permutation of its ribbon graph**, for every
permutation of the signed letters of a finite alphabet. -/
theorem faceTurn_eq_facePerm {α : Type} [Fintype α] [DecidableEq α] (N : Perm (α × Bool)) :
    faceTurn N = (toRibbonGraph N).facePerm :=
  rfl

/-- Renaming the letters along a bijection renames the face turn. With `faceTurn_eq_facePerm` this
describes the face turn for a finite alphabet in any universe. -/
theorem permCongr_faceTurn {α β : Type*} (e : α ≃ β) (N : Perm (α × Bool)) :
    (e.prodCongr (Equiv.refl Bool)).permCongr (faceTurn N) =
      faceTurn ((e.prodCongr (Equiv.refl Bool)).permCongr N) := by
  ext1 ⟨b, s⟩
  simp [Equiv.permCongr_apply, faceTurn_apply]

/-- When the darts of a ribbon graph are named by signed letters, so that the two darts of an edge
get the two signs of one letter, the face permutation becomes the face turn of the rotation read
backwards. -/
theorem permCongr_facePerm (Γ : CombinatorialMap) {α : Type*} (f : Γ.H ≃ α × Bool)
    (hf : ∀ h, f (Γ.opp h) = ((f h).1, !(f h).2)) :
    f.permCongr Γ.facePerm = faceTurn (f.permCongr Γ.rot.symm) := by
  ext1 x
  have h := hf (f.symm x)
  rw [f.apply_symm_apply] at h
  rw [faceTurn_apply, ← h]
  simp [Equiv.permCongr_apply, CombinatorialMap.facePerm]

/-- **The face permutation of every ribbon graph is a face turn**: the darts can be named by signed
letters, the edges of the graph, such that the two darts of an edge get its two signs, and then the
face permutation is the face turn of the rotation read backwards. -/
theorem exists_permCongr_facePerm (Γ : CombinatorialMap) : ∃ f : Γ.H ≃ Γ.Edge × Bool,
    (∀ h, (f h).1 = Γ.edge h) ∧ (∀ h, f (Γ.opp h) = ((f h).1, !(f h).2)) ∧
      f.permCongr Γ.facePerm = faceTurn (f.permCongr Γ.rot.symm) := by
  obtain ⟨f, hf, hopp⟩ := CombinatorialMap.exists_signs Γ
  exact ⟨f, hf, hopp, permCongr_facePerm Γ f hopp⟩

end Published2.Links.CyclicOrder
