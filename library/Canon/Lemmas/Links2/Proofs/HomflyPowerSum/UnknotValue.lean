/-
The power sums of the rows are the values of the decorated unknot.
-/
import Canon.Lemmas.LMOV.Congruence.UnknotValue
import Canon.Published2.HomflyPowerSum

/-!
# The unknot decorated by a power sum

`LMOV.Congruence.circlePowerSum` names, for `k : ℕ`, the power sums whose complete functions are
the values of the rescaled Markov trace at the rows.  They are the values
`Published2.HomflyPowerSum.unknotValue` of the unknot decorated by the `k`-th power sum of the
annulus.

## Main results

* `Published2.Links.HomflyPowerSum.circlePowerSum_eq_unknotValue`: the two agree for every `k`.
* `Published2.Links.HomflyPowerSum.unknotValue_neg`: the value is even in `k`, so the values for
  `k : ℕ` are all the values.
-/

namespace Published2.Links.HomflyPowerSum

open Published2.HomflyPowerSum

variable {K : Type*} [Field K]

/-- The power sum `LMOV.Congruence.circlePowerSum` of the rows is the value of the unknot decorated
by the `k`-th power sum of the annulus, for all parameters and every `k`. -/
theorem circlePowerSum_eq_unknotValue (s v : Kˣ) (k : ℕ) :
    LMOV.Congruence.circlePowerSum s v k = unknotValue v s k := by
  simp only [LMOV.Congruence.circlePowerSum, LMOV.Congruence.skeinE, unknotValue, zpow_neg,
    zpow_natCast, inv_pow]

/-- The value of the decorated unknot does not change when `k` changes its sign. -/
theorem unknotValue_neg (s v : Kˣ) (k : ℤ) : unknotValue v s (-k) = unknotValue v s k := by
  rw [unknotValue, unknotValue, neg_neg, ← neg_sub, ← neg_sub (((s ^ k : Kˣ) : K)), neg_div_neg_eq]

end Published2.Links.HomflyPowerSum
