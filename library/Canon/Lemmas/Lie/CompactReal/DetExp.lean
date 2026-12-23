/-
The exponential of a traceless matrix has determinant one.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The exponential of a traceless matrix has determinant one
-/

open NormedSpace Module Topology Set
open scoped Matrix.Norms.L2Operator

namespace Gauge

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The exponential of a matrix of trace zero has determinant `1`. -/
theorem det_exp_of_trace_eq_zero {X : Matrix m m ℂ} (hX : X.trace = 0) : (exp X).det = 1 := by
  let +nondep : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℝ _
  have hdiff : DifferentiableAt ℝ (Matrix.det : Matrix m m ℂ → ℂ) 1 := by
    have he : ∀ i j : m, Differentiable ℝ fun M : Matrix m m ℂ => M i j := fun i j =>
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).differentiable
    rw [show (Matrix.det : Matrix m m ℂ → ℂ) = fun M => ∑ s : Equiv.Perm m,
      ((Equiv.Perm.sign s : ℤ) : ℂ) * ∏ i, M (s i) i from funext fun M => Matrix.det_apply' M]
    fun_prop
  have hline : HasDerivAt (fun t : ℝ => (1 + t • X).det) 0 0 := by
    set P := (Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • X.map Polynomial.C)).divX.divX
    have hP : HasDerivAt (fun t : ℝ => P.eval (t : ℂ) * (t : ℂ) ^ 2) 0 0 := by
      have h1 := (P.hasDerivAt ((0 : ℝ) : ℂ)).comp_ofReal
      have h2 := ((hasDerivAt_pow 2 ((0 : ℝ) : ℂ))).comp_ofReal
      exact (h1.mul h2).congr_deriv (by simp)
    refine ((hP.const_add 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
    show (1 + t • X).det = 1 + P.eval (t : ℂ) * (t : ℂ) ^ 2
    rw [show t • X = (t : ℂ) • X from rfl, Matrix.det_one_add_smul, hX, zero_mul, add_zero]
  have h0 : HasDerivAt (fun t : ℝ => (exp (t • X)).det) 0 0 := by
    have hc : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
    have hl : HasDerivAt (fun t : ℝ => (1 : Matrix m m ℂ) + t • X) X 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const X).const_add (1 : Matrix m m ℂ)
    have h1 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
    have h2 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    exact h1.congr_deriv (h2.unique hline)
  have hall : ∀ s : ℝ, HasDerivAt (fun t : ℝ => (exp (t • X)).det) 0 s := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => (exp ((t - s) • X)).det) 0 s :=
      HasDerivAt.comp_sub_const (f := fun t : ℝ => (exp (t • X)).det) s s (by rwa [sub_self])
    refine ((h1.const_mul (exp (s • X)).det).congr_deriv (mul_zero _)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    show (exp (t • X)).det = (exp (s • X)).det * (exp ((t - s) • X)).det
    rw [← Matrix.det_mul, ← exp_add_of_commute (((Commute.refl X).smul_left _).smul_right _),
      ← add_smul, add_sub_cancel]
  have h := is_const_of_deriv_eq_zero (fun t => (hall t).differentiableAt)
    (fun t => (hall t).deriv) 1 0
  simpa using h

end Gauge
