/-
The quantum factorial of the model of the small quantum group and the official one.
-/
import Canon.Models.QuantumSl2.QBinomial
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic

/-!
# Quantum factorials

The proofs take the quantum factorial `UqSl2.Gaussian.qFact p m = [1] [2] ⋯ [m]`,
`[n] = 1 + p + ⋯ + p^(n-1)`, at an element `p` of a field. The official `qFactorial` is the same
product at a unit. So the two agree at every `p ≠ 0`; at `p = 0`, where the official factorial is
not defined, all factors are `1`.

## Main results

* `Published2.Links.QFactorial.qFact_eq`: the two factorials agree at every unit.
* `Published2.Links.QFactorial.qFact_zero`: the value at zero.
-/

namespace Published2.Links.QFactorial

open Finset

variable {k : Type*} [Field k]

/-- The quantum integers of the proofs are the official ones. -/
theorem qInt_eq (q : kˣ) (n : ℕ) : UqSl2.Gaussian.qInt (q : k) n = qInt q n := by
  simp [UqSl2.Gaussian.qInt, qInt]

/-- **The quantum factorials agree**: at every unit `q` of a field, so at every element that is not
zero, the factorial `[m]_q!` of the proofs is the official one. -/
theorem qFact_eq (q : kˣ) (m : ℕ) : UqSl2.Gaussian.qFact (q : k) m = qFactorial q m :=
  prod_congr rfl fun j _ => by
    rw [qInt_eq, Nat.cast_succ]

/-- At zero, which is no unit, the factorial of the proofs is `1`. -/
theorem qFact_zero (m : ℕ) : UqSl2.Gaussian.qFact (0 : k) m = 1 :=
  prod_eq_one fun j _ => by
    simp [UqSl2.Gaussian.qInt, sum_range_succ', zero_pow]

end Published2.Links.QFactorial
