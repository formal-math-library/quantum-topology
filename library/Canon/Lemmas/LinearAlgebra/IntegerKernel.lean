/-
The real kernel of an integer matrix.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The real kernel of an integer matrix

The real solutions of a homogeneous linear system with integer coefficients are combinations of
its integer solutions (`Matrix.mem_span_intKer`): the coordinates of a real solution in a basis
of `ℝ` over `ℚ` are rational solutions.
-/

noncomputable section

namespace Matrix

variable {m n : Type*} [Fintype n]

/-- A rational vector is a multiple of an integer vector. -/
theorem exists_int_eq_mul (q : n → ℚ) :
    ∃ (D : ℚ) (v : n → ℤ), D ≠ 0 ∧ ∀ j, (v j : ℚ) = D * q j := by
  classical
  refine ⟨∏ l, ((q l).den : ℚ), fun j => (q j).num * ∏ l ∈ Finset.univ.erase j, ((q l).den : ℤ),
    Finset.prod_ne_zero_iff.2 fun l _ => Nat.cast_ne_zero.2 (q l).den_nz, fun j => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  push_cast
  rw [← Rat.mul_den_eq_num (q j)]
  ring

/-- **The real kernel of an integer matrix is spanned by its integer kernel.** -/
theorem mem_span_intKer (M : Matrix m n ℤ) {x : n → ℝ}
    (hx : M.map (Int.cast : ℤ → ℝ) *ᵥ x = 0) :
    x ∈ Submodule.span ℝ ((fun (v : n → ℤ) j => (v j : ℝ)) '' {v | M *ᵥ v = 0}) := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let s := Finset.univ.biUnion fun j => (b.repr (x j)).support
  have hsum : x = ∑ α ∈ s, b α • fun j => (b.repr (x j) α : ℝ) := by
    funext j
    rw [Finset.sum_apply]
    conv_lhs => rw [← b.linearCombination_repr (x j)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_subset_zero_on_sdiff
      (fun α hα => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hα⟩) (fun α hα => ?_) fun α _ => ?_
    · rw [Pi.smul_apply, Finsupp.notMem_support_iff.1 (Finset.mem_sdiff.1 hα).2, Rat.cast_zero,
        smul_zero]
    · rw [Pi.smul_apply, Rat.smul_def, smul_eq_mul, mul_comm]
  rw [hsum]
  refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
  obtain ⟨D, v, hD, hv⟩ := exists_int_eq_mul fun j => b.repr (x j) α
  have hq : ∀ i, ∑ j, (M i j : ℚ) * b.repr (x j) α = 0 := fun i => by
    have h : b.repr (∑ j, (M i j : ℚ) • x j) α = 0 := by
      rw [show ∑ j, (M i j : ℚ) • x j = (0 : ℝ) by
        have := congrFun hx i
        simpa [mulVec, dotProduct, Rat.smul_def] using this, map_zero, Finsupp.zero_apply]
    simpa [map_sum] using h
  have hker : M *ᵥ v = 0 := funext fun i => Int.cast_injective (α := ℚ) (by
    simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hv, Pi.zero_apply, Int.cast_zero]
    rw [← mul_zero D, ← hq i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring)
  have hcast : (fun j => (b.repr (x j) α : ℝ)) = (D : ℝ)⁻¹ • fun j => (v j : ℝ) := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, show (v j : ℝ) = ((v j : ℚ) : ℝ) by norm_cast, hv,
      Rat.cast_mul, inv_mul_cancel_left₀ (Rat.cast_ne_zero.2 hD)]
  rw [hcast]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hker, rfl⟩)

end Matrix
