import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The sign of the degree of the wide edges after a coordinate

In the cube of resolutions of a braid word of length `L`, a wide edge at the letter `l` has
homological degree `-1` or `1` according to the sign `e l` of the letter.  The sum of these
degrees over the wide edges after a coordinate `j` has the parity of their number.

## Main results

* `KhovanovRozansky.Rasmussen.negOnePow_sum_ite_lt`: the sign of the sum of the degrees is the
  sign of the number of wide edges after `j`.
-/

namespace KhovanovRozansky
namespace Rasmussen

/-- The sign of a sum of degrees `±1` of the `true` coordinates after `j` is the sign of their
number. -/
theorem negOnePow_sum_ite_lt {L : ℕ} (e ε : Fin L → Bool) (j : Fin L) :
    (((∑ l : Fin L, if j < l then (if ε l then (if e l then (-1 : ℤ) else 1) else 0)
        else 0).negOnePow : ℤˣ) : ℤ) =
      (-1 : ℤ) ^ (Finset.univ.filter fun l : Fin L => j < l ∧ ε l = true).card := by
  rw [← Int.coe_negOnePow_natCast, Units.val_inj, Int.negOnePow_eq_iff, Finset.card_filter,
    Nat.cast_sum, ← Finset.sum_sub_distrib, even_iff_two_dvd]
  refine Finset.dvd_sum fun l _ => ?_
  by_cases h : j < l <;> cases ε l <;> cases e l <;> simp [h]

end Rasmussen
end KhovanovRozansky
