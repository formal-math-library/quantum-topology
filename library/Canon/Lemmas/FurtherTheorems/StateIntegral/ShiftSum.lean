/-
The products in the q-difference equations of a state integral as sums of shifts.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.ShiftFactors

/-!
# The products in the q-difference equations as sums of shifts

The q-difference equations of a state integral are written with products of factors `1 - q^(-s) E_j`
in the shifts `E_j`.  Such a product is a finite sum of shifts, one for each set of factors.

## Main result

* `FurtherTheorems.StateIntegral.shiftOperator_shiftFactors`
-/

open MvPolynomial

namespace FurtherTheorems.StateIntegral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indices of the factors of a product. -/
def factorSet (c : ι → ℤ) : Finset (Σ _ : ι, ℕ) :=
  Finset.univ.sigma fun j => Finset.range (c j).toNat

omit [Fintype ι] in
/-- The product of the shifts in some factors, as an element of the lattice. -/
def totalShift (T : Finset (Σ _ : ι, ℕ)) : ι → ℤ :=
  ∑ t ∈ T, Pi.single t.1 1

/-- **The products of the equations as finite sums.** -/
theorem shiftOperator_shiftFactors {K : Type*} [Field K] (q : K) (c : ι → ℤ) (y : (ι → ℤ) → K)
    (l : ι → ℤ) : shiftOperator (shiftFactors q c) y l = ∑ T ∈ (factorSet c).powerset,
      (-1) ^ T.card * (q ^ ∑ t ∈ T, t.2)⁻¹ * y (l + totalShift T) := by
  have h : shiftFactors q c = ∏ t ∈ factorSet c, (1 - C (q ^ t.2)⁻¹ * X t.1) := by
    rw [factorSet, Finset.prod_sigma]
    rfl
  rw [h]
  generalize factorSet c = I
  induction I using Finset.induction_on generalizing l with
  | empty => simp [totalShift]
  | insert a I ha ih =>
    rw [Finset.prod_insert ha, shiftOperator_mul, Module.End.mul_apply, shiftOperator_one_sub, ih,
      ih, Finset.sum_powerset_insert ha, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun T hT => ?_
    have haT : a ∉ T := fun h => ha (Finset.mem_powerset.1 hT h)
    rw [Finset.card_insert_of_notMem haT, Finset.sum_insert haT, totalShift, totalShift,
      Finset.sum_insert haT, ← add_assoc, pow_succ, pow_add, mul_inv]
    ring

/-- The shifts in the sum. -/
theorem totalShift_mem {c : ι → ℤ} {T : Finset (Σ _ : ι, ℕ)} (hT : T ∈ (factorSet c).powerset)
    (j : ι) : 0 ≤ totalShift T j ∧ totalShift T j ≤ (c j).toNat := by
  have h (t : Σ _ : ι, ℕ) : 0 ≤ (Pi.single t.1 1 : ι → ℤ) j := by
    rw [Pi.single_apply]
    split_ifs <;> simp
  rw [totalShift, Finset.sum_apply]
  refine ⟨Finset.sum_nonneg fun t _ => h t, (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.mem_powerset.1 hT) fun t _ _ => h t).trans ?_⟩
  rw [factorSet, Finset.sum_sigma]
  simp [Pi.single_apply]

end FurtherTheorems.StateIntegral
