/-
Fractions of finite sums of characters of a torus.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMulWithZero

/-!
# Fractions of finite sums of characters

The value of a finite sum `∑_y u^y A_y` at a point `u` of the torus is compatible with products, so
two fractions of finite sums that represent one series have the same value.

## Main statements

* `FurtherNotions.TransferMatrix.sum_mulFinite`: the value of a product.
* `FurtherNotions.TransferMatrix.mulFinite_sum_smul`: a product acts on a series by its factors.
* `FurtherNotions.TransferMatrix.smul_finsum_comm`: the values of two fractions.
-/

namespace FurtherNotions.TransferMatrix

variable {I : Type*} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The product of two finite sums, the first with coefficients in `ℂ`. -/
noncomputable def mulFinite (B : (I → ℤ) →₀ ℂ) (A : (I → ℤ) →₀ M) : (I → ℤ) →₀ M :=
  B.sum fun z b => b • A.mapDomain (z + ·)

/-- Its coefficients. -/
theorem mulFinite_apply (B : (I → ℤ) →₀ ℂ) (A : (I → ℤ) →₀ M) (y : I → ℤ) :
    mulFinite B A y = B.sum fun z b => b • A (y - z) := by
  rw [mulFinite, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finsupp.smul_apply]
  congr 1
  conv_lhs => rw [← add_sub_cancel z y]
  exact Finsupp.mapDomain_apply (add_right_injective z) _ _

/-- The product of two finite sums acts on a series by the two factors. -/
theorem mulFinite_sum_smul (B B' : (I → ℤ) →₀ ℂ) (T : (I → ℤ) → M) (y : I → ℤ) :
    ((mulFinite B B').sum fun z b => b • T (y - z)) =
      B.sum fun z b => b • B'.sum fun z' b' => b' • T (y - z - z') := by
  have h0 (z : I → ℤ) : (0 : ℂ) • T (y - z) = 0 := zero_smul _ _
  have h1 (z : I → ℤ) (b b' : ℂ) : (b + b') • T (y - z) = b • T (y - z) + b' • T (y - z) :=
    add_smul _ _ _
  rw [mulFinite, Finsupp.sum_sum_index h0 h1]
  refine Finsupp.sum_congr fun z _ => ?_
  rw [Finsupp.sum_smul_index' h0, Finsupp.sum_mapDomain_index (by simp)
    (by simp [mul_add, add_smul]), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun z' _ => ?_
  rw [smul_eq_mul, mul_smul, sub_sub]

variable [Fintype I]

/-- The value of a finite sum. -/
theorem finsum_smul_coe (A : (I → ℤ) →₀ M) (u : I → ℂˣ) :
    ∑ᶠ y : I → ℤ, ((∏ i, u i ^ y i : ℂˣ) : ℂ) • A y =
      A.sum fun y t => ((∏ i, u i ^ y i : ℂˣ) : ℂ) • t :=
  finsum_eq_sum_of_support_subset _ fun y hy => by
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    exact fun h => hy (by simp [h])

/-- The value of a product is the product of the values. -/
theorem sum_mulFinite (B : (I → ℤ) →₀ ℂ) (A : (I → ℤ) →₀ M) (u : I → ℂˣ) :
    ((mulFinite B A).sum fun y t => ((∏ i, u i ^ y i : ℂˣ) : ℂ) • t) =
      (B.sum fun y t => ((∏ i, u i ^ y i : ℂˣ) : ℂ) • t) •
        A.sum fun y t => ((∏ i, u i ^ y i : ℂˣ) : ℂ) • t := by
  have h0 (y : I → ℤ) : ((∏ i, u i ^ y i : ℂˣ) : ℂ) • (0 : M) = 0 := smul_zero _
  have h1 (y : I → ℤ) (s t : M) : ((∏ i, u i ^ y i : ℂˣ) : ℂ) • (s + t) =
      ((∏ i, u i ^ y i : ℂˣ) : ℂ) • s + ((∏ i, u i ^ y i : ℂˣ) : ℂ) • t := smul_add _ _ _
  rw [mulFinite, Finsupp.sum_sum_index h0 h1, Finsupp.sum, Finsupp.sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finsupp.sum_smul_index' h0, Finsupp.sum_mapDomain_index (by simp) (by simp [smul_add]),
    Finsupp.smul_sum]
  refine Finsupp.sum_congr fun y _ => ?_
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul, smul_smul, smul_eq_mul]
  congr 1
  ring

/-- Two fractions `A / B` and `A' / B'` of a series `T` have the same value: `B' A = B A'`. -/
theorem smul_finsum_comm {T : (I → ℤ) → M} {A A' : (I → ℤ) →₀ M} {B B' : (I → ℤ) →₀ ℂ}
    (hT : ∀ y, (B.sum fun z b => b • T (y - z)) = A y)
    (hT' : ∀ y, (B'.sum fun z b => b • T (y - z)) = A' y) (u : I → ℂˣ) :
    (∑ᶠ y : I → ℤ, ((∏ i, u i ^ y i : ℂˣ) : ℂ) • B' y) •
        ∑ᶠ y : I → ℤ, ((∏ i, u i ^ y i : ℂˣ) : ℂ) • A y =
      (∑ᶠ y : I → ℤ, ((∏ i, u i ^ y i : ℂˣ) : ℂ) • B y) •
        ∑ᶠ y : I → ℤ, ((∏ i, u i ^ y i : ℂˣ) : ℂ) • A' y := by
  simp only [finsum_smul_coe, ← sum_mulFinite]
  congr 1
  refine Finsupp.ext fun y => ?_
  simp only [mulFinite_apply, ← hT, ← hT', Finsupp.smul_sum]
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun z _ => Finsupp.sum_congr fun z' _ => ?_
  rw [smul_comm, sub_right_comm]

end FurtherNotions.TransferMatrix
