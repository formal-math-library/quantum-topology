import Canon.Lemmas.Hecke.Index.SignIdempotent
import Canon.Published.Hecke.WenzlParameter

/-!
# The Markov parameter in the computation of the index

The idempotent that computes the index of the shifted subalgebra is built from a trace with the
Markov parameter `HeckeAlgebraB.SignStep.zParam`. It is the parameter of Wenzl's Markov trace.

## Main results

* `Published.Links.WenzlParameter.zParam_eq`: the two parameters agree for `q ≠ 1`.
* `Published.Links.WenzlParameter.zParam_eq_iff`: they agree exactly for `q ≠ 1` or `k = 0`.
-/

namespace Published.Links.WenzlParameter

open HeckeAlgebraB

/-- **The Markov parameter in the computation of the index.**  For `q ≠ 1` and every `k`, the
parameter `HeckeAlgebraB.SignStep.zParam q k` is the parameter `Published.Hecke.wenzlParameter q k`
of Wenzl's trace. -/
theorem zParam_eq {q : ℂ} (hq : q ≠ 1) (k : ℕ) :
    SignStep.zParam q k = Hecke.wenzlParameter q k := by
  rw [Hecke.wenzlParameter, Hecke.quantumInteger, if_neg hq, zpow_natCast, div_div_eq_mul_div]

/-- At `q = 1` the fraction `q ^ k (q - 1) / (q ^ k - 1)` has no meaning, and the two parameters
differ for `k ≠ 0`: `HeckeAlgebraB.SignStep.zParam` is `0` and `Published.Hecke.wenzlParameter` is
the limit `1 / k`. -/
theorem zParam_eq_iff (q : ℂ) (k : ℕ) :
    SignStep.zParam q k = Hecke.wenzlParameter q k ↔ q ≠ 1 ∨ k = 0 := by
  rcases eq_or_ne q 1 with rfl | hq
  · simp [SignStep.zParam, Hecke.wenzlParameter, Hecke.quantumInteger, eq_comm]
  · simp [zParam_eq hq, hq]

end Published.Links.WenzlParameter
