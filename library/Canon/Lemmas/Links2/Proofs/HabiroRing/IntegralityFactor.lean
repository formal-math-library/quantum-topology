/-
The shifted `q`-Pochhammer polynomial of the proofs and the official integrality factor.
-/
import Canon.Lemmas.HabiroRing.ShiftedPochhammer
import Canon.Published2.UnifiedWRT.IntegralityFactor

/-!
# The polynomial `(q^(k+1); q)_(k+1) / (1 - q)`

The proofs give the quotient as a product of a geometric sum and the last `k` factors, officially it
is the quotient of polynomials.

## Main result

* `Published2.Links.IntegralityFactor.shiftedPochhammer_eq`: the two polynomials are equal.
-/

open Polynomial

namespace Published2.Links.IntegralityFactor

/-- The shifted `q`-Pochhammer polynomial of the proofs is the official integrality factor of the
unified invariant. -/
theorem shiftedPochhammer_eq (k : ℕ) :
    HabiroRingB.shiftedPochhammer k = Published2.UnifiedWRT.integralityFactor k := by
  have h : Ring.qPochhammer (X ^ (k + 1)) X (k + 1) =
      (X - C 1) * -HabiroRingB.shiftedPochhammer k := by
    rw [C_1, mul_neg, ← neg_mul, neg_sub, HabiroRingB.one_sub_X_mul_shiftedPochhammer]
    exact Finset.prod_congr rfl fun j _ => by rw [← pow_add]
  rw [Published2.UnifiedWRT.integralityFactor, h,
    mul_divByMonic_cancel_left _ (monic_X_sub_C 1), neg_neg]

end Published2.Links.IntegralityFactor
