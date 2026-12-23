/-
Link pictures: the cyclic order of the edges of a component.
-/
import Canon.Lemmas.Kontsevich.Link.Picture

/-!
# The cyclic order of the edges of a component of a link picture

In a link picture every component comes with the list of its edges in their cyclic order.  When
no list repeats an edge and the list of a component consists of the edges of that component
(the first two conditions of `LinkPicture.IsMorseLike`), the next edge `succ e` and the previous
edge `pred e` lie on the component of `e`, they are inverse to each other, and the place of
`succ e` in the list is the place of `e` plus one, or `0` after the last edge.

## Main results

* `LinkPicture.comp_succ`, `LinkPicture.comp_pred`: the neighbours of an edge lie on its
  component.
* `LinkPicture.rank_succ`: the place of the next edge.
* `LinkPicture.succ_pred`, `LinkPicture.pred_succ`: the two are inverse to each other.
* `LinkPicture.eq_of_comp_eq_of_rank_eq`: an edge is determined by its component and its place.
-/

namespace Kontsevich

namespace LinkInvariance

namespace LinkPicture

variable {k : ℕ} (M : LinkPicture k)

section

variable {M}
variable (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i)
include hmem

/-- An edge lies in the list of its component. -/
theorem mem_order_comp (e : Fin M.c) : e ∈ M.order (M.comp e) :=
  (hmem e (M.comp e)).2 rfl

/-- The place of an edge in the list of its component is less than the length of the list. -/
theorem rank_lt_length (e : Fin M.c) : M.rank e < (M.order (M.comp e)).length :=
  List.idxOf_lt_length_iff.2 (mem_order_comp hmem e)

/-- The edge at the place of `e` in the list of its component is `e`. -/
theorem getElem_rank (e : Fin M.c) :
    (M.order (M.comp e))[M.rank e]'(rank_lt_length hmem e) = e :=
  List.getElem_idxOf (rank_lt_length hmem e)

/-- The list of the component of an edge has an element. -/
theorem length_order_comp_pos (e : Fin M.c) : 0 < (M.order (M.comp e)).length :=
  List.length_pos_of_mem (mem_order_comp hmem e)

/-- An edge is determined by its component and its place in the list of the component. -/
theorem eq_of_comp_eq_of_rank_eq {e e' : Fin M.c} (hc : M.comp e = M.comp e')
    (hr : M.rank e = M.rank e') : e = e' := by
  have h1 := getElem_rank hmem e
  have h2 := getElem_rank hmem e'
  rw [← h1, ← h2]
  simp only [hc, hr]

/-- The previous edge lies in the list of the component. -/
theorem pred_mem_order (e : Fin M.c) : M.pred e ∈ M.order (M.comp e) := by
  apply List.mem_of_formPerm_apply_mem (l := M.order (M.comp e))
  unfold pred
  rw [Equiv.apply_symm_apply]
  exact mem_order_comp hmem e

/-- The previous edge lies on the same component. -/
theorem comp_pred (e : Fin M.c) : M.comp (M.pred e) = M.comp e :=
  (hmem _ _).1 (pred_mem_order hmem e)

/-- The edge after the previous edge is the edge itself. -/
theorem succ_pred (e : Fin M.c) : M.succ (M.pred e) = e := by
  unfold succ
  rw [comp_pred hmem e]
  exact Equiv.apply_symm_apply _ e

variable (hnd : ∀ i, (M.order i).Nodup)
include hnd

omit hmem in
/-- The list of the edges of a component is not longer than the number of all edges. -/
theorem length_order_le (i : Fin k) : (M.order i).length ≤ M.c := by
  have h := (hnd i).length_le_card
  rwa [Fintype.card_fin] at h

/-- The place of an edge in the list of its component is less than the number of all edges. -/
theorem rank_lt (e : Fin M.c) : M.rank e < M.c :=
  lt_of_lt_of_le (rank_lt_length hmem e) (length_order_le hnd _)

/-- The next edge is the one at the next place of the list, cyclically. -/
theorem succ_eq_getElem (e : Fin M.c) :
    M.succ e = (M.order (M.comp e))[(M.rank e + 1) % (M.order (M.comp e)).length]'
      (Nat.mod_lt _ (length_order_comp_pos hmem e)) := by
  have h := List.formPerm_apply_getElem (M.order (M.comp e)) (hnd _) (M.rank e)
    (rank_lt_length hmem e)
  rw [getElem_rank hmem e] at h
  exact h

/-- The next edge lies in the list of the component. -/
theorem succ_mem_order (e : Fin M.c) : M.succ e ∈ M.order (M.comp e) := by
  rw [succ_eq_getElem hmem hnd e]
  exact List.getElem_mem _

/-- The next edge lies on the same component. -/
theorem comp_succ (e : Fin M.c) : M.comp (M.succ e) = M.comp e :=
  (hmem _ _).1 (succ_mem_order hmem hnd e)

/-- The place of the next edge: one more than the place of the edge, and `0` after the last
edge of the component. -/
theorem rank_succ (e : Fin M.c) :
    M.rank (M.succ e) =
      if M.rank e + 1 = (M.order (M.comp e)).length then 0 else M.rank e + 1 := by
  have h1 : M.rank (M.succ e) = (M.order (M.comp e)).idxOf (M.succ e) := by
    unfold rank
    rw [comp_succ hmem hnd e]
  rw [h1, succ_eq_getElem hmem hnd e, (hnd _).idxOf_getElem]
  have h2 := rank_lt_length hmem e
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The edge before the next edge is the edge itself. -/
theorem pred_succ (e : Fin M.c) : M.pred (M.succ e) = e := by
  unfold pred
  rw [comp_succ hmem hnd e]
  exact Equiv.symm_apply_apply _ e

/-- Passing to the next edge is injective. -/
theorem succ_injective : Function.Injective M.succ := fun e e' h => by
  rw [← pred_succ hmem hnd e, h, pred_succ hmem hnd e']

end

/-- An edge whose next edge has the other direction is not its own next edge. -/
theorem succ_ne_self_of_up {M : LinkPicture k} {e : Fin M.c} (h : M.up (M.succ e) = !M.up e) :
    M.succ e ≠ e := by
  intro h'
  rw [h'] at h
  cases hu : M.up e <;> simp [hu] at h

end LinkPicture

end LinkInvariance

end Kontsevich
