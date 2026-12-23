/-
The slots of the strands of a thin knot, block by block and step by step.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Data

/-!
# Slots and steps

## Main results

* `KnotContact.Thin.Blocks.slot_succ`: the slots after one more block.
* `KnotContact.Thin.Blocks.renumber_slot`: the slots after one more step.
-/

namespace KnotContact.Thin.Blocks

open Braid

variable {n m q : ℕ} (β : Blocks n)

/-- The slots after one more block. -/
theorem slot_succ (j : ℕ) (i : Fin n) : β.slot (j + 1) i =
    (β.getD j none).elim (β.slot j i) fun g => BraidGroup.adjSwap n g.1 (β.slot j i) := by
  rw [slot, List.take_add_one, List.reduceOption, List.filterMap_append, strandPerm_append,
    Equiv.Perm.mul_apply, List.getD_eq_getElem?_getD]
  obtain _ | _ | g := β[j]?
  all_goals rfl

theorem slot_of_length_le {j : ℕ} (hj : β.length ≤ j) : β.slot j = β.slot β.length := by
  rw [slot, slot, List.take_of_length_le hj, List.take_length]

/-- The slots after one more step. -/
theorem renumber_slot {k : ℕ} (hk : k < 2 * m) (i : Fin n) :
    β.renumber q (k : ZMod (2 * m)) (β.slot (k / q) i) = β.slot ((k + 1) / q) i := by
  rw [renumber, letter, ZMod.val_natCast_of_lt hk, Nat.succ_div]
  split_ifs with h
  · rw [slot_succ]
    obtain _ | g := β.getD (k / q) none
    all_goals rfl
  · rfl

/-- The strands keep their slots after the last block. -/
theorem renumber_of_length_le {k : ℕ} (hk : k < 2 * m) (hk' : β.length * q ≤ k) :
    β.renumber q (k : ZMod (2 * m)) = 1 := by
  rw [renumber, letter, ZMod.val_natCast_of_lt hk]
  split_ifs with h
  · rw [List.getD_eq_default _ _
      ((Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos h k.succ_pos)).2 hk'), Option.elim_none]
  · rfl

end KnotContact.Thin.Blocks
