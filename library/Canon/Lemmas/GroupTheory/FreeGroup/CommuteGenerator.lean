/-
Reduced words of elements of a free group that commute with a generator.
-/
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Elements that commute with a generator of a free group

A reduced word with a letter put in front of it and a letter behind it stays reduced when neither
cancels.  So conjugation by a generator lengthens a word that neither begins with the generator
nor with its inverse, and such a word does not commute with the generator.

* `FreeGroup.IsReduced.cons_append_singleton`
* `FreeGroup.fst_eq_of_mem_head?_toWord_of_commute_of`
-/

namespace FreeGroup

variable {α : Type*}

/-- A reduced word stays reduced when a letter is put in front of it and a letter behind it,
provided neither cancels against its neighbour. -/
theorem IsReduced.cons_append_singleton {L : List (α × Bool)} (hL : IsReduced L) (hne : L ≠ [])
    {a b : α × Bool} (ha : ∀ c ∈ L.head?, a.1 = c.1 → a.2 = c.2)
    (hb : ∀ c ∈ L.getLast?, c.1 = b.1 → c.2 = b.2) : IsReduced (a :: (L ++ [b])) := by
  have h1 : IsReduced (L ++ [b]) :=
    List.isChain_append.2 ⟨hL, List.isChain_singleton b, fun x hx y hy => by
      have hy' : y = b := by simpa using hy.symm
      rw [hy']
      exact hb x hx⟩
  refine List.isChain_cons.2 ⟨fun y hy => ?_, h1⟩
  rw [List.head?_append_of_ne_nil _ hne] at hy
  exact ha y hy

variable [DecidableEq α]

/-- The reduced word of an element of a free group that commutes with a generator `x` starts
with `x` or its inverse: otherwise conjugating by a suitable power `±1` of `x` would give a longer
reduced word for the same element. -/
theorem fst_eq_of_mem_head?_toWord_of_commute_of {x : α} {w : FreeGroup α}
    (h : Commute w (of x)) {c : α × Bool} (hc : c ∈ w.toWord.head?) : c.1 = x := by
  by_contra hne
  have hw : w.toWord ≠ [] := by
    intro h0
    rw [h0] at hc
    simp at hc
  obtain ⟨s, hs⟩ : ∃ s : Bool, ∀ d ∈ w.toWord.getLast?, d.1 = x → d.2 = !s := by
    refine ⟨!(w.toWord.getLast hw).2, fun d hd _ => ?_⟩
    rw [List.getLast?_eq_some_getLast hw] at hd
    have hd' : w.toWord.getLast hw = d := by simpa using hd
    rw [hd', Bool.not_not]
  have hred : IsReduced ((x, s) :: (w.toWord ++ [(x, !s)])) := by
    refine IsReduced.cons_append_singleton isReduced_toWord hw (fun d hd h' => ?_) hs
    have hd' : d = c := Option.mem_unique hd hc
    rw [hd'] at h'
    exact absurd h'.symm hne
  have hg : Commute w (mk [(x, s)]) := by
    cases s
    · exact Commute.inv_right h
    · exact h
  have hmk : mk ((x, s) :: (w.toWord ++ [(x, !s)])) = w := by
    have h1 : mk ((x, s) :: (w.toWord ++ [(x, !s)])) =
        mk [(x, s)] * mk w.toWord * (mk [(x, s)])⁻¹ := by
      rw [inv_mk, mul_mk, mul_mk]
      rfl
    rw [h1, mk_toWord, ← hg.eq, mul_inv_cancel_right]
  have h2 := congrArg toWord hmk
  rw [toWord_mk, hred.reduce_eq] at h2
  have h3 := congrArg List.length h2
  simp only [List.length_cons, List.length_append, List.length_nil] at h3
  omega

end FreeGroup
