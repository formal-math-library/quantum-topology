/-
The products in the q-difference equations of a state integral.
-/
import Canon.FurtherTheorems.StateIntegral

/-!
# The products in the q-difference equations

* `FurtherTheorems.StateIntegral.shiftOperator_shiftFactors_add_single`: one more factor in a product.
-/

open MvPolynomial

namespace FurtherTheorems.StateIntegral

variable {ι K : Type*} [Field K] [Fintype ι]

@[simp] theorem shiftFactors_zero (q : K) : shiftFactors q (0 : ι → ℤ) = 1 := by
  simp [shiftFactors]

variable [DecidableEq ι]

/-- **One more factor** in a product of the equations. -/
theorem shiftOperator_shiftFactors_add_single (q : K) (b : ι → ℕ) (i : ι) (y : (ι → ℤ) → K)
    (l : ι → ℤ) :
    shiftOperator (shiftFactors q fun j => ((b + Pi.single i 1 : ι → ℕ) j : ℤ)) y l =
      shiftOperator (shiftFactors q fun j => (b j : ℤ)) y l -
        (q ^ b i)⁻¹ * shiftOperator (shiftFactors q fun j => (b j : ℤ)) y (l + Pi.single i 1) := by
  have h : shiftFactors q (fun j => ((b + Pi.single i 1 : ι → ℕ) j : ℤ)) =
      (1 - C (q ^ b i)⁻¹ * X i) * shiftFactors q fun j => (b j : ℤ) := by
    simp only [shiftFactors, Int.toNat_natCast]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (a := i) _ _ (Finset.mem_univ i), ← mul_assoc]
    congr 1
    · simp [Finset.prod_range_succ, mul_comm]
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp [Finset.ne_of_mem_erase hj]
  rw [h, shiftOperator_mul, Module.End.mul_apply, shiftOperator_one_sub]

end FurtherTheorems.StateIntegral
