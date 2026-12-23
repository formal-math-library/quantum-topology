/-
The factors of the series of the state integral are powers of the Pochhammer symbol.
-/
import Canon.KnotResurgence.QDifference
import Canon.Published3.Algebra.IntegerPochhammer

/-!
# The value of a factor

## Main results

* `QDifference.Factor.value_eq_zpow`: a factor is a power of the symbol `(p x; p)_L`.
-/

open Complex Finset

namespace QDifference

/-- **A factor is a power of the Pochhammer symbol**: its value is the power `-power` of
`(p x; p)_L` with `x = e^(slope ε)` and the integer `L = form·v + shift`. -/
theorem Factor.value_eq_zpow {s : ℕ} (F : Factor s) {p : ℂ} (hp : p ≠ 0) (ε : ℂ)
    (v : Fin (s + 1) → ℤ) :
    F.value p ε v = Published3.qPochhammerInt (p * exp (F.slope * ε)) p
      (∑ i, F.form i * v i + F.shift) ^ (-F.power) := by
  simp only [Factor.value]
  rcases ∑ i, F.form i * v i + F.shift with n | m
  · simp [Published3.qPochhammerInt, Ring.qPochhammer, pow_succ', mul_right_comm]
  · simp only [Published3.qPochhammerInt, Ring.qPochhammer, inv_zpow', neg_neg]
    rw [show (-Int.negSucc m).toNat = m + 1 from rfl, show (Int.negSucc m).toNat = 0 from rfl,
      prod_range_zero, div_one, ← prod_range_reflect]
    refine congrArg (· ^ F.power) (prod_congr rfl fun i hi => ?_)
    have e : p ^ (-((m + 1 - 1 - i : ℕ) : ℤ)) = p * p ^ (-(m + 1 : ℤ)) * p ^ i := by
      rw [← zpow_one_add₀ hp, ← zpow_natCast, ← zpow_add₀ hp]
      have := mem_range.1 hi
      congr 1
      omega
    rw [e]
    ring

end QDifference
