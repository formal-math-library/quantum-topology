/-
Arcs of a cyclic word and sums over its gaps.
-/
import Canon.Lemmas.GoldmanTuraev.Gap.DoubleBracket
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Arcs and gaps of a cyclic word

The gaps of a word are numbered by natural numbers modulo its length.  Between two gaps there is
an arc; from a gap to itself it is either empty or runs once round the word.

## Main definitions

* `GoldmanTuraev.Gap.shortArc`, `GoldmanTuraev.Gap.longArc`: the two conventions for the arcs.
* `GoldmanTuraev.Gap.sum_gaps`: a sum over gaps as a sum over the letters before them.
-/

open FreeGroup (mk)

noncomputable section

namespace GoldmanTuraev.Gap

variable {n : ℕ} (w : List (Letter n))

/-- The element of the letters from the gap `a` to the gap `b`, trivial when the gaps agree. -/
def shortArc (a b : ℕ) : FreeGroup (Fin n) :=
  mk ((w.rotate a).take ((b + (w.length - a % w.length)) % w.length))

/-- The element of the letters from the gap `a` to the gap `b`, the whole word when they agree. -/
def longArc (a b : ℕ) : FreeGroup (Fin n) :=
  mk ((w.rotate a).take ((b + (w.length - a % w.length) + (w.length - 1)) % w.length + 1))

theorem shortArc_mod_left (a b : ℕ) : shortArc w (a % w.length) b = shortArc w a b := by
  rw [shortArc, shortArc, List.rotate_mod, Nat.mod_mod]

theorem shortArc_mod_right (a b : ℕ) : shortArc w a (b % w.length) = shortArc w a b := by
  rw [shortArc, shortArc, Nat.mod_add_mod]

theorem longArc_mod_right (a b : ℕ) : longArc w a (b % w.length) = longArc w a b := by
  rw [longArc, longArc, add_assoc (b % w.length), Nat.mod_add_mod, ← add_assoc]

theorem wordClass_between (P Q : Fin w.length) :
    wordClass (between w P Q) = ConjClasses.mk (shortArc w P Q) := by
  rw [wordClass, between, shortArc, Nat.mod_eq_of_lt P.isLt]

theorem shortArc_self (a : ℕ) (ha : a < w.length) : shortArc w a a = 1 := by
  rw [shortArc, Nat.mod_eq_of_lt ha, show a + (w.length - a) = w.length by omega, Nat.mod_self]
  rfl

theorem longArc_self (a : ℕ) (ha : a < w.length) :
    longArc w a a = mk (w.drop a) * mk (w.take a) := by
  rw [longArc, Nat.mod_eq_of_lt ha,
    show a + (w.length - a) + (w.length - 1) = w.length - 1 + w.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega), show w.length - 1 + 1 = w.length by omega,
    List.take_of_length_le (by rw [List.length_rotate]), List.rotate_eq_drop_append_take ha.le,
    FreeGroup.mul_mk]

theorem longArc_eq_shortArc {a b : ℕ} (ha : a < w.length) (hb : b < w.length) (hab : a ≠ b) :
    longArc w a b = shortArc w a b := by
  rw [longArc, shortArc, Nat.mod_eq_of_lt ha]
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · rw [show b + (w.length - a) + (w.length - 1) = b - a - 1 + w.length + w.length by omega,
      show b + (w.length - a) = b - a + w.length by omega, Nat.add_mod_right, Nat.add_mod_right,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      show b - a - 1 + 1 = b - a by omega]
  · rw [show b + (w.length - a) + (w.length - 1) = b + (w.length - a) - 1 + w.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      show b + (w.length - a) - 1 + 1 = b + (w.length - a) by omega]

/-- An arc that does not pass the end of the word. -/
theorem shortArc_of_le {a b : ℕ} (hab : a ≤ b) (ha : a < w.length) (hb : b - a < w.length)
    (hbm : b ≤ w.length) : shortArc w a b = mk ((w.drop a).take (b - a)) := by
  rw [shortArc, Nat.mod_eq_of_lt ha, show b + (w.length - a) = b - a + w.length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hb, List.rotate_eq_drop_append_take ha.le,
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- An arc that passes the end of the word. -/
theorem shortArc_of_lt {a b : ℕ} (hba : b < a) (ha : a ≤ w.length) :
    shortArc w a b = mk (w.drop a) * mk (w.take b) := by
  rcases ha.eq_or_lt with rfl | ha'
  · rw [shortArc, Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hba,
      List.rotate_length, List.drop_length]
    exact (one_mul _).symm
  · rw [shortArc, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt (by omega),
      List.rotate_eq_drop_append_take ha, List.take_append, List.length_drop, List.take_take,
      List.take_of_length_le (by rw [List.length_drop]; omega),
      show b + (w.length - a) - (w.length - a) = b by omega, min_eq_left (by omega),
      FreeGroup.mul_mk]

/-- An arc that does not pass the end of the word, between distinct gaps. -/
theorem longArc_of_lt {a b : ℕ} (hab : a < b) (hbm : b ≤ w.length) :
    longArc w a b = mk ((w.drop a).take (b - a)) := by
  rw [longArc, Nat.mod_eq_of_lt (by omega : a < w.length),
    show b + (w.length - a) + (w.length - 1) = b - a - 1 + w.length + w.length by omega,
    Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
    show b - a - 1 + 1 = b - a by omega, List.rotate_eq_drop_append_take (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- An arc that passes the end of the word, perhaps all round. -/
theorem longArc_of_le {a b : ℕ} (hba : b ≤ a) (ha : a < w.length) :
    longArc w a b = mk (w.drop a) * mk (w.take b) := by
  rw [longArc, Nat.mod_eq_of_lt ha,
    show b + (w.length - a) + (w.length - 1) = b + (w.length - a) - 1 + w.length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
    show b + (w.length - a) - 1 + 1 = b + (w.length - a) by omega,
    List.rotate_eq_drop_append_take ha.le, List.take_append, List.length_drop, List.take_take,
    List.take_of_length_le (by rw [List.length_drop]; omega),
    show b + (w.length - a) - (w.length - a) = b by omega, min_eq_left hba, FreeGroup.mul_mk]

/-- A piece of the word, with its last letter split off. -/
theorem mk_take_succ_sub {a b : ℕ} (hab : a ≤ b) (hb : b < w.length) :
    mk ((w.drop a).take (b + 1 - a)) = mk ((w.drop a).take (b - a)) * letter w[b] := by
  rw [show b + 1 - a = b - a + 1 by omega,
    List.take_succ_eq_append_getElem (by rw [List.length_drop]; omega), ← FreeGroup.mul_mk]
  simp [show a + (b - a) = b by omega]

/-- A piece of the word, with its first letter split off. -/
theorem mk_drop_take {a b : ℕ} (hab : a < b) (ha : a < w.length) :
    mk ((w.drop a).take (b - a)) = letter w[a] * mk ((w.drop (a + 1)).take (b - (a + 1))) := by
  rw [List.drop_eq_getElem_cons ha, show b - a = b - (a + 1) + 1 by omega, List.take_succ_cons,
    mk_cons]

theorem mk_take_succ {j : ℕ} (hj : j < w.length) :
    mk (w.take (j + 1)) = mk (w.take j) * letter w[j] := by
  rw [List.take_succ_eq_append_getElem hj, ← FreeGroup.mul_mk]

theorem mk_drop_eq {j : ℕ} (hj : j < w.length) :
    mk (w.drop j) = letter w[j] * mk (w.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj, mk_cons]

theorem mk_rotate {j : ℕ} (hj : j ≤ w.length) :
    mk (w.rotate j) = mk (w.drop j) * mk (w.take j) := by
  rw [List.rotate_eq_drop_append_take hj, FreeGroup.mul_mk]

/-- A sum over the gaps, by the letters before them. -/
theorem sum_gaps {M : Type*} [AddCommMonoid M] (F : ℤ → ℕ → M)
    (hF : ∀ a i, F a (i % w.length) = F a i) :
    ∑ P : Fin w.length, F (gapStart w P) P = ∑ j : Fin w.length, F (exit w[j.val]) (j + 1) := by
  rw [← Equiv.sum_comp (finRotate w.length)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : NeZero w.length := ⟨(Nat.zero_le j.val |>.trans_lt j.isLt).ne'⟩
  have hval : (finRotate w.length j).val = (j.val + 1) % w.length := by
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hprev : ((finRotate w.length j).val + (w.length - 1)) % w.length = j.val := by
    rw [hval, Nat.mod_add_mod, show j.val + 1 + (w.length - 1) = j.val + w.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hstart : gapStart w (finRotate w.length j) = exit w[j.val] := by
    simp only [gapStart, hprev]
  rw [hstart, hval, hF]

end GoldmanTuraev.Gap

end
