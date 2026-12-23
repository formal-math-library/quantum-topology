import Canon.KhovanovRozansky.Rasmussen

/-!
# Sums over the letters of a braid word and the writhe

The writhe of the closed braid of a word `w` is the number of letters that are generators minus
the number of letters that are inverses of generators.  The degree shifts of the cube of
resolutions of `w` are sums over the letters of values that depend only on the sign of the
letter, and on whether the resolution has a wide edge there; this file evaluates them against
the writhe.

## Main results

* `KhovanovRozansky.Rasmussen.sum_map_ite`: the sum of a value `a` over the generators and `b`
  over their inverses.
* `KhovanovRozansky.Rasmussen.sum_map_ite_neg_one`, `sum_map_ite_nat`: the cases `(-1, 1)` and
  `(n, -n)`: minus the writhe, and `n` times the writhe.
* `KhovanovRozansky.Rasmussen.sum_map_ite_nat_sub_shift`: the degree shift of a vertex of the
  cube.
-/

namespace KhovanovRozansky
namespace Rasmussen

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The sum over the letters of a word of a value `a` at the generators and `b` at their
inverses. -/
theorem sum_map_ite (a b : ℤ) :
    (w.map fun l => if l.2 then a else b).sum =
      a * (w.countP fun l => l.2) + b * (w.countP fun l => !l.2) := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons, List.countP_cons]
    cases l.2 <;> simp <;> ring

/-- The sum of `-1` over the generators and `1` over their inverses is minus the writhe. -/
theorem sum_map_ite_neg_one : (w.map fun l => if l.2 then (-1 : ℤ) else 1).sum = -writhe w := by
  rw [sum_map_ite, writhe]
  ring

/-- The sum of `n` over the generators and `-n` over their inverses is `n` times the writhe. -/
theorem sum_map_ite_nat (n : ℕ) :
    (w.map fun l => if l.2 then (n : ℤ) else -n).sum = n * writhe w := by
  rw [sum_map_ite, writhe]
  ring

/-- The degree shift of a vertex of the cube of a word: `n` times the writhe minus the shifts
of the letters is the writhe plus twice the number of wide edges at inverses of generators. -/
theorem sum_map_ite_nat_sub_shift (n : ℕ) (ε : Fin w.length → Bool) :
    (w.map fun l => if l.2 then (n : ℤ) else -n).sum -
        (∑ j : Fin w.length,
          if (w.get j).2 then (n : ℤ) - 1 else if ε j then -1 - n else 1 - n) =
      writhe w + 2 * ((Finset.univ.filter
        fun j : Fin w.length => ε j = true ∧ (w.get j).2 = false).card : ℤ) := by
  have hw : writhe w = ∑ j : Fin w.length, if (w.get j).2 then (1 : ℤ) else -1 := by
    have h := sum_map_ite w 1 (-1)
    rw [← Fin.sum_univ_fun_getElem w fun l => if l.2 then (1 : ℤ) else -1] at h
    rw [writhe]
    simp only [List.get_eq_getElem]
    linarith
  rw [← Fin.sum_univ_fun_getElem w fun l => if l.2 then (n : ℤ) else -n, hw, Finset.card_filter,
    Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [List.get_eq_getElem]
  cases (w[j]).2 <;> cases ε j <;> simp <;> ring

end Rasmussen
end KhovanovRozansky
