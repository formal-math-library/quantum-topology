/-
The value and the first derivatives at one of a Laurent polynomial in several variables.
-/
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# First-order expansions of Laurent polynomials

A Laurent polynomial in variables `t i` with integer coefficients is an element of
`AddMonoidAlgebra ℤ (ι → ℤ)`. Its value where the variable `t j` is `1 + ε` with `ε² = 0` and the
other variables are `1` is a dual number: the sum of the coefficients plus `ε` times the derivative.

## Main definitions and results

* `Published3.firstOrderExpansion j`: the homomorphism to the dual numbers.
* `Published3.fst_firstOrderExpansion`: its first part is the sum of the coefficients.
* `Published3.snd_firstOrderExpansion`: its second part is the derivative at one.
-/

open scoped DualNumber

namespace Published3

variable {ι : Type*}

/-- The value of a Laurent polynomial where the variable of `j` is `1 + ε` and the others are
`1`. -/
noncomputable def firstOrderExpansion (j : ι) : AddMonoidAlgebra ℤ (ι → ℤ) →ₐ[ℤ] ℤ[ε] :=
  AddMonoidAlgebra.lift ℤ ℤ[ε] (ι → ℤ)
    { toFun := fun v => 1 + (v.toAdd j : ℤ) • ε
      map_one' := by simp
      map_mul' := fun v w => by
        rw [toAdd_mul, Pi.add_apply, add_smul, mul_add, add_mul, add_mul, smul_mul_smul_comm,
          DualNumber.eps_mul_eps, smul_zero, one_mul, one_mul, mul_one]
        ring }

/-- The expansion of a monomial. -/
theorem firstOrderExpansion_single (j : ι) (v : ι → ℤ) (c : ℤ) :
    firstOrderExpansion j (.single v c) = c • (1 + v j • ε) := by
  rw [firstOrderExpansion, AddMonoidAlgebra.lift_single]
  rfl

/-- The first part of the expansion is the sum of the coefficients. -/
theorem fst_firstOrderExpansion (j : ι) (p : AddMonoidAlgebra ℤ (ι → ℤ)) :
    (firstOrderExpansion j p).fst = p.coeff.sum fun _ c => c := by
  rw [firstOrderExpansion, AddMonoidAlgebra.lift_apply, Finsupp.sum, Finsupp.sum,
    TrivSqZeroExt.fst_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

/-- The second part of the expansion is the derivative at one. -/
theorem snd_firstOrderExpansion (j : ι) (p : AddMonoidAlgebra ℤ (ι → ℤ)) :
    (firstOrderExpansion j p).snd = p.coeff.sum fun v c => c * v j := by
  rw [firstOrderExpansion, AddMonoidAlgebra.lift_apply, Finsupp.sum, Finsupp.sum,
    TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

end Published3
