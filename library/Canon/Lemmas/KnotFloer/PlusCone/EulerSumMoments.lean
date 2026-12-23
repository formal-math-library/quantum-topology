/-
The moments of two gradings, read from their signed generating function.
-/
import Canon.Casson.Walker
import Canon.HeegaardFloer.Holomorphic.KnotFiltered

/-!
# The moments of a symmetric Euler sum

When the sum `∑ (-1) ^ M x * t ^ A x` over finitely many generators is symmetric under `t ↦ t⁻¹`
with value `1` at `t = 1`, the moments `∑ (-1) ^ M x * A x ^ j` of orders zero and one are `1` and
`0`, and the moment of order two is the number `Γ` of Walker's surgery formula.

## Main results

* `KnotFloer.PlusCone.moments_eulerSum`: the three moments.
-/

noncomputable section

open LaurentPolynomial

namespace KnotFloer.PlusCone

open HeegaardFloer.IsKnotFilteredComplex (eulerSum)
open Casson.IsWalkerInvariant (gamma)

variable {G : Type*} {M A : G → ℤ} [Fintype G]

/-- A sum over the terms of `∑ (-1) ^ M x * t ^ A x` is the sum over the generators. -/
theorem coeff_sum_eulerSum (j : ℕ) :
    ((eulerSum M A).coeff.sum fun a c => (c : ℚ) * (a : ℚ) ^ j) =
      ((∑ x, ((M x).negOnePow : ℤ) * A x ^ j : ℤ) : ℚ) := by
  rw [eulerSum, finsum_eq_sum_of_fintype, AddMonoidAlgebra.coeff_sum,
    ← Finsupp.sum_finsetSum_index (by simp) (fun a b c => by push_cast; ring), Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [T, AddMonoidAlgebra.smul_single, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp), smul_eq_mul, mul_one]
  push_cast
  rfl

/-- The value at one of `∑ (-1) ^ M x * t ^ A x`. -/
theorem eval₂_one_eulerSum :
    eval₂ (RingHom.id ℤ) 1 (eulerSum M A) = ∑ x, ((M x).negOnePow : ℤ) := by
  simp only [eulerSum, finsum_eq_sum_of_fintype, map_sum, map_zsmul, eval₂_T, one_zpow,
    Units.val_one, smul_eq_mul, mul_one]

/-- The sum with `t ↦ t⁻¹` is that of the opposite second grading. -/
theorem invert_eulerSum : invert (eulerSum M A) = eulerSum M fun x => -A x := by
  simp only [eulerSum, finsum_eq_sum_of_fintype, map_sum, map_zsmul, invert_T]

/-- A symmetric sum with value one at one has moments `1`, `0` and `Γ`. -/
theorem moments_eulerSum (hinv : invert (eulerSum M A) = eulerSum M A)
    (hone : eval₂ (RingHom.id ℤ) 1 (eulerSum M A) = 1) :
    (∑ x, ((M x).negOnePow : ℤ)) = 1 ∧ (∑ x, ((M x).negOnePow : ℤ) * A x) = 0 ∧
      ((∑ x, ((M x).negOnePow : ℤ) * A x ^ 2 : ℤ) : ℚ) = gamma (eulerSum M A) := by
  have h0 : (∑ x, ((M x).negOnePow : ℤ)) = 1 := eval₂_one_eulerSum.symm.trans hone
  have h1 : (∑ x, ((M x).negOnePow : ℤ) * A x) = 0 := by
    have e := coeff_sum_eulerSum (M := M) (A := fun x => -A x) 1
    rw [← invert_eulerSum, hinv, coeff_sum_eulerSum] at e
    have := Int.cast_injective (α := ℚ) e
    simp only [pow_one, mul_neg, Finset.sum_neg_distrib] at this
    omega
  refine ⟨h0, h1, ?_⟩
  have e0 := coeff_sum_eulerSum (M := M) (A := A) 0
  have e1 := coeff_sum_eulerSum (M := M) (A := A) 1
  simp only [pow_zero, mul_one, pow_one, h0, h1] at e0 e1
  rw [gamma, e0, e1, coeff_sum_eulerSum]
  simp

end KnotFloer.PlusCone

end
