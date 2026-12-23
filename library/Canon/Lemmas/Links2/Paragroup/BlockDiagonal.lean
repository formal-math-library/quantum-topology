import Mathlib.Data.Matrix.Block

/-!
# Products with block diagonal matrices, entry by entry

The product of a block diagonal matrix with another matrix only sums over one block.

## Main results

* `Published2.Paragroup.blockDiagonal'_mul_apply`
* `Published2.Paragroup.mul_blockDiagonal'_apply`
-/

namespace Published2.Paragroup

open Matrix

variable {o α p : Type*} {m n : o → Type*} [DecidableEq o] [Fintype o] [NonUnitalNonAssocSemiring α]

/-- An entry of a block diagonal matrix times another matrix is a sum over one block. -/
theorem blockDiagonal'_mul_apply [∀ i, Fintype (n i)] (M : ∀ i, Matrix (m i) (n i) α)
    (N : Matrix (Σ i, n i) p α) (i : o) (x : m i) (y : p) :
    (blockDiagonal' M * N) ⟨i, x⟩ y = ∑ z, M i x z * N ⟨i, z⟩ y := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun z _ => by rw [blockDiagonal'_apply_eq]
  · intro j _ hj
    exact Finset.sum_eq_zero fun z _ => by rw [blockDiagonal'_apply_ne _ _ _ hj.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- An entry of a matrix times a block diagonal matrix is a sum over one block. -/
theorem mul_blockDiagonal'_apply [∀ i, Fintype (m i)] (M : ∀ i, Matrix (m i) (n i) α)
    (N : Matrix p (Σ i, m i) α) (i : o) (x : n i) (y : p) :
    (N * blockDiagonal' M) y ⟨i, x⟩ = ∑ z, N y ⟨i, z⟩ * M i z x := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun z _ => by rw [blockDiagonal'_apply_eq]
  · intro j _ hj
    exact Finset.sum_eq_zero fun z _ => by rw [blockDiagonal'_apply_ne _ _ _ hj, mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

end Published2.Paragroup
