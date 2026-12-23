/-
The real trace form of matrices over a real division algebra.
-/
import Canon.Goldman.RealCharacter
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.StdBasis

/-!
# The real trace form

The real character is a trace, so the trace form is symmetric and invariant under conjugation; it
pairs a non-zero entry with its inverse to the real dimension of the algebra, so it is
nondegenerate.

## Main results

* `Goldman.realCharacter_mul_comm`, `Goldman.realTraceForm_conj`: symmetry and invariance.
* `Goldman.eq_zero_of_forall_realTraceForm_eq_zero`: nondegeneracy.
-/

noncomputable section

namespace Goldman

variable {K : Type*} {n : Type*} [Fintype n]

/-- The real character does not depend on the order of two factors. -/
theorem realCharacter_mul_comm [Ring K] [Algebra ℝ K] [Module.Free ℝ K] [Module.Finite ℝ K]
    (A B : Matrix n n K) : realCharacter (A * B) = realCharacter (B * A) := by
  have h : ∀ C D : Matrix n n K,
      realLinearAction (C * D) = realLinearAction C * realLinearAction D :=
    fun C D => LinearMap.ext fun v => (Matrix.mulVec_mulVec v C D).symm
  rw [realCharacter, realCharacter, h, h, LinearMap.trace_mul_comm]

variable [DecidableEq n]

/-- The trace form is invariant under conjugation. -/
theorem realTraceForm_conj [Ring K] [Algebra ℝ K] [Module.Free ℝ K] [Module.Finite ℝ K]
    (g : (Matrix n n K)ˣ) (X Y : Matrix n n K) :
    realTraceForm K n (g.1 * X * (g⁻¹).1) (g.1 * Y * (g⁻¹).1) = realTraceForm K n X Y := by
  show realCharacter (g.1 * X * (g⁻¹).1 * (g.1 * Y * (g⁻¹).1)) = realCharacter (X * Y)
  rw [show g.1 * X * (g⁻¹).1 * (g.1 * Y * (g⁻¹).1) = g.1 * (X * Y * (g⁻¹).1) by
    simp [mul_assoc], realCharacter_mul_comm]
  simp [mul_assoc]

/-- The trace form is nondegenerate. -/
theorem eq_zero_of_forall_realTraceForm_eq_zero [DivisionRing K] [Algebra ℝ K]
    [FiniteDimensional ℝ K] {X : Matrix n n K}
    (h : ∀ Y, realTraceForm K n X Y = 0) : X = 0 := by
  ext i j
  by_contra hij
  have h1 : realCharacter (X * Matrix.single j i (X i j)⁻¹) = 0 := h _
  refine hij ?_
  let b := Module.Free.chooseBasis ℝ K
  have h2 : realCharacter (X * Matrix.single j i (X i j)⁻¹) =
      LinearMap.trace ℝ K (LinearMap.mulLeft ℝ (X i j * (X i j)⁻¹)) := by
    rw [realCharacter, LinearMap.trace_eq_matrix_trace ℝ (Pi.basis fun _ : n => b),
      LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [realLinearAction, Pi.basis_apply, Matrix.mul_single_apply_same, mul_assoc]
    · intro l _ hl
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [realLinearAction, Pi.basis_apply, Matrix.mul_single_apply_of_ne, hl]
    · simp
  rw [h2, mul_inv_cancel₀ hij, LinearMap.mulLeft_one, LinearMap.trace_id] at h1
  exact absurd h1 (Nat.cast_ne_zero.2 Module.finrank_pos.ne')

end Goldman
