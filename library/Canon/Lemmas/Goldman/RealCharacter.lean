/-
The real character of matrices over a real algebra and Mathlib's traces.
-/
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Goldman.RealCharacter

/-!
# The real character of the standard representation as a trace

* `Goldman.realCharacter_eq_trace`: the real character of a matrix over a real algebra `K` of finite
  dimension is the trace over the real numbers of the multiplication by the sum of its diagonal
  entries.
* `Goldman.realCharacter_eq_re_trace`: for a complex matrix it is twice the real part of the trace.
-/

namespace Goldman

variable {K : Type*} [Ring K] [Algebra ℝ K] [Module.Finite ℝ K] {n : Type*} [Fintype n]

/-- The real character of a matrix is the trace over the real numbers of the multiplication by the
sum of its diagonal entries. -/
theorem realCharacter_eq_trace (A : Matrix n n K) :
    realCharacter A = LinearMap.trace ℝ K (Algebra.lmul ℝ K A.trace) := by
  classical
  have h : realLinearAction A = ∑ i, ∑ j, (LinearMap.single ℝ (fun _ : n => K) i ∘ₗ
      Algebra.lmul ℝ K (A i j)) ∘ₗ LinearMap.proj j := by
    refine LinearMap.ext fun v => funext fun i => ?_
    simp [realLinearAction, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
  rw [realCharacter, h, map_sum, Matrix.trace, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single i]
  · rw [LinearMap.trace_comp_comm']
    exact congrArg _ (LinearMap.ext fun x => by simp)
  · intro j _ hj
    rw [LinearMap.trace_comp_comm']
    exact (congrArg _ (LinearMap.ext fun x => by simp [hj])).trans (map_zero _)
  · simp

/-- The real character of a complex matrix is twice the real part of its trace. -/
theorem realCharacter_eq_re_trace (A : Matrix n n ℂ) : realCharacter A = 2 * A.trace.re := by
  rw [realCharacter_eq_trace, LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI]
  simp [Matrix.trace_fin_two, LinearMap.toMatrix_apply, two_mul]

end Goldman
