/-
Trace-like functionals on a matrix algebra are the multiples of the trace.
-/
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace-like functionals on matrices

A linear functional `φ` on the `n × n` matrices over a commutative ring with
`φ (x * y) = φ (y * x)` vanishes on the matrix units off the diagonal and takes one value on
those of the diagonal, so that it is that value times the trace.

## Main results

* `Frobenius.MatrixWitness.eq_mul_trace_of_mul_comm`: `φ x = φ Eₐₐ * tr x`.
-/

namespace Frobenius

namespace MatrixWitness

variable {k : Type*} [CommRing k] {n : Type*} [Fintype n] [DecidableEq n]

/-- A linear functional `φ` on a matrix algebra with `φ (x * y) = φ (y * x)` is a multiple of
the trace: `φ x = φ Eₐₐ * tr x`, for any index `a`. -/
theorem eq_mul_trace_of_mul_comm (φ : Matrix n n k →ₗ[k] k)
    (h : ∀ x y : Matrix n n k, φ (x * y) = φ (y * x)) (a : n) (x : Matrix n n k) :
    φ x = φ (Matrix.single a a 1) * Matrix.trace x := by
  have hdiag : ∀ i : n, φ (Matrix.single i i 1) = φ (Matrix.single a a 1) := by
    intro i
    have h1 : Matrix.single i i (1 : k) = Matrix.single i a 1 * Matrix.single a i 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    have h2 : Matrix.single a a (1 : k) = Matrix.single a i 1 * Matrix.single i a 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    rw [h1, h, ← h2]
  have hoff : ∀ i j : n, i ≠ j → φ (Matrix.single i j 1) = 0 := by
    intro i j hij
    have h1 : Matrix.single i j (1 : k) = Matrix.single i i 1 * Matrix.single i j 1 := by
      rw [Matrix.single_mul_single_same, mul_one]
    have h2 : Matrix.single i j (1 : k) * Matrix.single i i 1 = 0 :=
      Matrix.single_mul_single_of_ne _ _ _ _ (fun e : j = i => hij e.symm) _
    rw [h1, h, h2, map_zero]
  have hsingle : ∀ (i j : n) (c : k), φ (Matrix.single i j c) =
      c * if i = j then φ (Matrix.single a a 1) else 0 := by
    intro i j c
    have hc : Matrix.single i j c = c • Matrix.single i j (1 : k) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hc, map_smul, smul_eq_mul]
    split_ifs with hij
    · subst hij
      rw [hdiag]
    · rw [hoff i j hij]
  have hx : φ x = ∑ i : n, ∑ j : n, φ (Matrix.single i j (x i j)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_sum φ _ _
  rw [hx, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [hsingle, if_neg (Ne.symm hji), mul_zero])
    (fun hi => absurd (Finset.mem_univ i) hi), hsingle, if_pos rfl, Matrix.diag_apply, mul_comm]

end MatrixWitness

end Frobenius
