import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Polynomials
import Mathlib.RingTheory.Polynomial.Dickson

/-!
# Power sums and Dickson polynomials

The power sum `x ^ m + y ^ m`, as a polynomial in the sum `s` and the product `p` of `x` and `y`,
is the value at `s` of the Dickson polynomial of the first kind with parameter `p`.

## Main results

* `Published.Links.PowerSum.powerSum_eq_eval_dickson`.
-/

open Canon.LinkHomology.KhovanovRozansky

namespace Published.Links.PowerSum

variable {R : Type*} [CommRing R]

/-- **Power sums.** In every commutative ring, `Canon.LinkHomology.KhovanovRozansky.powerSum s p m`
is the value at `s` of `Polynomial.dickson 1 p m`. -/
theorem powerSum_eq_eval_dickson (s p : R) :
    ∀ m : ℕ, powerSum s p m = (Polynomial.dickson 1 p m).eval s
  | 0 => by
    rw [powerSum, Polynomial.dickson_zero]
    norm_num
  | 1 => by simp [powerSum]
  | m + 2 => by
    simp [powerSum, Polynomial.dickson_add_two, powerSum_eq_eval_dickson s p m,
      powerSum_eq_eval_dickson s p (m + 1)]

end Published.Links.PowerSum
