import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# The sign twist of a cube of resolutions

The vertices of the cube of resolutions of a braid word of length `L` are the maps
`ε : Fin L → Bool`; let `k` be the number of `true` values of `ε`.  Two vertices that differ at
one coordinate `j` have numbers of `true` values `k₀` and `k₀ + 1`, where `k₀` counts the `true`
values off `j`, and `(k₀ + 1).choose 2 = k₀.choose 2 + k₀`.  So the twist of a vertex by the sign
`(-1) ^ k.choose 2` turns the sign of an edge by the `true` values after `j` into the sign by
the `true` values before `j`.

## Main results

* `KhovanovRozansky.Rasmussen.card_filter_eq_true`: the number of `true` values is the number
  before `j`, plus the number after `j`, plus the value at `j`.
* `KhovanovRozansky.Rasmussen.neg_one_pow_choose_two_mul`: the change of the edge signs under
  the twist.
-/

namespace KhovanovRozansky
namespace Rasmussen

/-- The number of `true` values of a map `f : Fin L → Bool` is the number of those before `j`,
plus the number of those after `j`, plus `1` if the value at `j` is `true`. -/
theorem card_filter_eq_true {L : ℕ} (f : Fin L → Bool) (j : Fin L) :
    (Finset.univ.filter fun l : Fin L => f l = true).card =
      (Finset.univ.filter fun l : Fin L => l < j ∧ f l = true).card +
        (Finset.univ.filter fun l : Fin L => j < l ∧ f l = true).card +
        if f j = true then 1 else 0 := by
  have hj : (if f j = true then 1 else 0) =
      ∑ l : Fin L, if l = j then (if f l = true then 1 else 0) else 0 := by
    rw [Fintype.sum_ite_eq' j fun l => if f l = true then 1 else 0]
  rw [hj, Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases lt_trichotomy l j with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

/-- The signs `(-1) ^ k.choose 2`, `k` the number of `true` values, of two vertices of a cube
that differ at the coordinate `j`, times the sign by the `true` values after `j`, is the sign by
the `true` values before `j`. -/
theorem neg_one_pow_choose_two_mul {L : ℕ} (ε : Fin L → Bool) (j : Fin L) (b : Bool)
    (hb : ε j ≠ b) :
    (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin L => ε l = true).card.choose 2 *
        (-1 : ℤ) ^
          (Finset.univ.filter fun l : Fin L => Function.update ε j b l = true).card.choose 2 *
        (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin L => j < l ∧ ε l = true).card =
      (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin L => l < j ∧ ε l = true).card := by
  have hlt : (Finset.univ.filter fun l : Fin L => l < j ∧ Function.update ε j b l = true) =
      Finset.univ.filter fun l : Fin L => l < j ∧ ε l = true :=
    Finset.filter_congr fun l _ =>
      and_congr_right fun h => by rw [Function.update_of_ne h.ne]
  have hgt : (Finset.univ.filter fun l : Fin L => j < l ∧ Function.update ε j b l = true) =
      Finset.univ.filter fun l : Fin L => j < l ∧ ε l = true :=
    Finset.filter_congr fun l _ =>
      and_congr_right fun h => by rw [Function.update_of_ne h.ne']
  have hsucc : ∀ n : ℕ, (-1 : ℤ) ^ (n + 1).choose 2 * (-1 : ℤ) ^ n.choose 2 = (-1) ^ n := by
    intro n
    rw [Nat.choose_succ_succ, Nat.choose_one_right, ← pow_add, add_assoc, ← two_mul, pow_add,
      pow_mul, neg_one_sq, one_pow, mul_one]
  rw [card_filter_eq_true ε j, card_filter_eq_true (Function.update ε j b) j, hlt, hgt,
    Function.update_self]
  generalize (Finset.univ.filter fun l : Fin L => l < j ∧ ε l = true).card = a
  generalize (Finset.univ.filter fun l : Fin L => j < l ∧ ε l = true).card = c
  have hc : (-1 : ℤ) ^ (a + c) * (-1) ^ c = (-1) ^ a := by
    rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  obtain ⟨hε, rfl⟩ | ⟨hε, rfl⟩ : (ε j = true ∧ b = false) ∨ (ε j = false ∧ b = true) := by
    cases h : ε j <;> cases b <;> simp_all
  · rw [hε, if_pos rfl, if_neg Bool.false_ne_true, add_zero, hsucc]
    exact hc
  · rw [hε, if_neg Bool.false_ne_true, if_pos rfl, add_zero,
      mul_comm ((-1 : ℤ) ^ (a + c).choose 2), hsucc]
    exact hc

end Rasmussen
end KhovanovRozansky
