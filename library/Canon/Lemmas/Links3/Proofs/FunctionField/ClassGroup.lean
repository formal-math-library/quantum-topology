import Canon.Lemmas.ClassicalLanglands.CurveField.DivisorClass
import Canon.Lemmas.Links3.Proofs.FunctionField.Divisor
import Canon.Published3.FunctionField.ClassGroup

/-!
# The divisor class group of a curve

Over an algebraically closed field the principal divisors and the divisor classes in the proofs are
the official ones.

## Main results

* `principalDivisors_eq`: the principal divisors.
* `exists_divisorClass_equiv`: the divisor classes.
-/

open AlgebraicSet Published3.FunctionField

namespace Published3.Links.Divisor

variable (k K : Type*) [Field k] [Field K] [Algebra k K] [IsAlgClosed k]
  [CurveField.IsCurveField k K]

/-- **The principal divisors.** -/
theorem principalDivisors_eq : CurveField.principalDivisors k K = principalDivisors k K := by
  ext D
  exact exists_congr fun f => and_congr_right fun _ => by rw [principal_eq]

/-- **The divisor classes**: the two class groups are isomorphic, with the same class for every
divisor. -/
theorem exists_divisorClass_equiv : ∃ e : CurveField.DivisorClass k K ≃+ DivisorClass k K,
    ∀ D : Place k K →₀ ℤ, e D = D :=
  ⟨QuotientAddGroup.quotientAddEquivOfEq (principalDivisors_eq k K), fun _ => rfl⟩

end Published3.Links.Divisor
