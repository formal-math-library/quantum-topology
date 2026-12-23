import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Integral vectors of small square length
-/

namespace FurtherTheory.VectorFusion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The integral vectors of square length one are the unit vectors and their opposites. -/
theorem dotProduct_self_eq_one_iff {ν : ι → ℤ} :
    ν ⬝ᵥ ν = 1 ↔ ∃ (i : ι) (u : ℤˣ), ν = Pi.single i (u : ℤ) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, ν i ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [dotProduct, hc] at h
    have hsum : ν i * ν i + ∑ j ∈ Finset.univ.erase i, ν j * ν j = 1 := by
      rw [← h]
      exact Finset.add_sum_erase _ (fun j => ν j * ν j) (Finset.mem_univ i)
    have hnn : ∀ j ∈ Finset.univ.erase i, 0 ≤ ν j * ν j := fun j _ => mul_self_nonneg _
    have hpos : 1 ≤ ν i * ν i := Int.add_one_le_iff.2 (mul_self_pos.2 hi)
    have hz : ∑ j ∈ Finset.univ.erase i, ν j * ν j = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg hnn)
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz
    have h1 : ν i * ν i = 1 := by linarith
    refine ⟨i, ⟨ν i, ν i, h1, h1⟩, funext fun j => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [Pi.single_eq_of_ne hj]
      exact mul_self_eq_zero.1 (hz' j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))
  · rintro ⟨i, u, rfl⟩
    rw [single_dotProduct, Pi.single_eq_same, ← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- The integral vectors of square length two are the sums of two different unit vectors, up to
signs. -/
theorem dotProduct_self_eq_two_iff {α : ι → ℤ} :
    α ⬝ᵥ α = 2 ↔ ∃ (i j : ι) (u v : ℤˣ), i ≠ j ∧
      α = Pi.single i (u : ℤ) + Pi.single j (v : ℤ) := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [dotProduct, hc] at h
    have hsum : α i * α i + ∑ j ∈ Finset.univ.erase i, α j * α j = 2 := by
      rw [← h]
      exact Finset.add_sum_erase _ (fun j => α j * α j) (Finset.mem_univ i)
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, α j * α j :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have h1 : α i * α i = 1 := by
      have hlt : α i * α i < 2 * 2 := by linarith
      have h2 : |α i| < 2 := by
        rw [← abs_mul_abs_self (α i)] at hlt
        exact lt_of_mul_self_lt_mul_self₀ (by norm_num) hlt
      have h3 : |α i| = 1 := le_antisymm (by linarith [Int.lt_iff_add_one_le.1 h2])
        (Int.one_le_abs hi)
      rw [← abs_mul_abs_self, h3, mul_one]
    set u : ℤˣ := ⟨α i, α i, h1, h1⟩
    obtain ⟨j, v, hv⟩ := (dotProduct_self_eq_one_iff (ν := α - Pi.single i (u : ℤ))).1 (by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h, dotProduct_single, single_dotProduct,
        single_dotProduct, Pi.single_eq_same]
      change 2 - α i * α i - (α i * α i - α i * α i) = 1
      rw [h1]; norm_num)
    refine ⟨i, j, u, v, ?_, by rw [← hv]; abel⟩
    rintro rfl
    have := congrFun hv i
    rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_same] at this
    change α i - α i = _ at this
    rw [sub_self] at this
    exact v.ne_zero this.symm
  · rintro ⟨i, j, u, v, hij, rfl⟩
    rw [add_dotProduct, dotProduct_add, dotProduct_add, single_dotProduct, single_dotProduct,
      single_dotProduct, single_dotProduct, Pi.single_eq_same, Pi.single_eq_same,
      Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, ← Units.val_mul, ← Units.val_mul,
      Int.units_mul_self, Int.units_mul_self]
    norm_num

end FurtherTheory.VectorFusion
