/-
The form `Re trace (X Y)` on complex matrices is symmetric and invariant under conjugation.
-/
import Canon.Gauge.Connection
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The trace form is symmetric and invariant

A bilinear form `B` on complex matrices with `B (X, Y) = c Re trace (X Y)` is symmetric, and it
is invariant under conjugation by every invertible matrix:
`B (g X g⁻¹, g Y g⁻¹) = B (X, Y)`.  The two facts are stated for the matrices of the Lie algebra
of a group `G` of matrices and the elements of `G`, in the form in which an invariant form on the
Lie algebra is asked for.
-/

open scoped Matrix.Norms.L2Operator

namespace Gauge

variable {n : ℕ}

/-- A bilinear form `B (X, Y) = c Re trace (X Y)` on complex matrices is symmetric on the Lie
algebra of every group `G` of matrices, and invariant there under conjugation by the elements of
`G`. -/
theorem forall_symm_and_forall_conj_of_smul_trace (G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
    {B : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ} {c : ℝ}
    (hB : ∀ X Y, B X Y = c * (X * Y).trace.re) :
    (∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G, B X Y = B Y X) ∧
      ∀ g ∈ G, ∀ h ∈ G, g * h = 1 → h * g = 1 →
        ∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G, B (g * X * h) (g * Y * h) = B X Y := by
  refine ⟨fun X _ Y _ => by rw [hB, hB, Matrix.trace_mul_comm], fun g _ h _ _ hhg X _ Y _ => ?_⟩
  have e : g * X * h * (g * Y * h) = g * (X * Y) * h := by
    calc g * X * h * (g * Y * h) = g * X * (h * g) * Y * h := by simp only [mul_assoc]
      _ = g * (X * Y) * h := by rw [hhg, mul_one, mul_assoc g X Y]
  rw [hB, hB, e, Matrix.trace_mul_cycle, hhg, one_mul]

/-- The bilinear form `B (X, Y) = Re trace (X Y)` on complex matrices is symmetric on the Lie
algebra of every group `G` of matrices, and invariant there under conjugation by the elements of
`G`. -/
theorem forall_symm_and_forall_conj_of_trace (G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
    {B : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ}
    (hB : ∀ X Y, B X Y = (X * Y).trace.re) :
    (∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G, B X Y = B Y X) ∧
      ∀ g ∈ G, ∀ h ∈ G, g * h = 1 → h * g = 1 →
        ∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G, B (g * X * h) (g * Y * h) = B X Y :=
  forall_symm_and_forall_conj_of_smul_trace G (c := 1) fun X Y => by rw [hB, one_mul]

end Gauge
