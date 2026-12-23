/-
Regularity in the second variable of convergent series in two variables.
-/
import Canon.Lemmas.SkeinStructure.PlaneGerm.Weierstrass
import Canon.Published2.PlaneGerm.Regular

/-!
# Series regular in the second variable

The proofs on germs of plane curves call a convergent series regular of order `n` in `y` if its
coefficients at `1`, `y`, …, `y ^ (n - 1)` vanish and the one at `y ^ n` does not.  This says that
the series `f(0, y)` has order `n`.

## Main results

* `Published2.Links.PlaneGerm.isYRegular_iff`
-/

namespace Published2.Links.PlaneGerm

/-- **Regular series** of the proofs are the official ones, for all orders and all convergent
series in two variables. -/
theorem isYRegular_iff {n : ℕ} {f : PlaneCurve.convergentSeries} :
    SkeinStructure.PlaneGerm.IsYRegular n f ↔ Published2.PlaneGerm.IsYRegular n f := by
  rw [SkeinStructure.PlaneGerm.IsYRegular, Published2.PlaneGerm.IsYRegular,
    PowerSeries.order_eq_nat, and_comm]
  simp only [PowerSeries.coeff_mk]

end Published2.Links.PlaneGerm
