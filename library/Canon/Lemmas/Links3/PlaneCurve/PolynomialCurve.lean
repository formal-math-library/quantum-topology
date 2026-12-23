/-
Plane curves with polynomial coordinates and their derivatives.
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Plane curves with polynomial coordinates

The derivatives of a curve whose two coordinates are polynomials, for computing examples.

## Main results

* `Published3.PlaneCurve.iteratedDeriv_polynomialCurve`: the derivatives are those of the
  polynomials.
* `Published3.PlaneCurve.contDiff_polynomialCurve`: the curve is smooth.
-/

open Polynomial

namespace Published3.PlaneCurve

/-- The plane curve `t ↦ (p(t), q(t))` of two real polynomials. -/
noncomputable def polynomialCurve (p q : ℝ[X]) (t : ℝ) : ℝ × ℝ :=
  (p.eval t, q.eval t)

/-- A curve with polynomial coordinates is smooth. -/
theorem contDiff_polynomialCurve (p q : ℝ[X]) {n : WithTop ℕ∞} :
    ContDiff ℝ n (polynomialCurve p q) :=
  (p.contDiff_aeval n).prodMk (q.contDiff_aeval n)

/-- The derivative of a curve with polynomial coordinates. -/
theorem deriv_polynomialCurve (p q : ℝ[X]) :
    deriv (polynomialCurve p q) = polynomialCurve (derivative p) (derivative q) :=
  funext fun t => ((p.hasDerivAt t).prodMk (q.hasDerivAt t)).deriv

/-- The higher derivatives of a curve with polynomial coordinates. -/
theorem iteratedDeriv_polynomialCurve (k : ℕ) (p q : ℝ[X]) :
    iteratedDeriv k (polynomialCurve p q) =
      polynomialCurve (derivative^[k] p) (derivative^[k] q) := by
  induction k generalizing p q with
  | zero => simp
  | succ k ih => rw [iteratedDeriv_succ', deriv_polynomialCurve, ih]; rfl

/-- The derivatives at `0` of a curve with polynomial coordinates are the coefficients times
factorials. -/
theorem iteratedDeriv_polynomialCurve_zero (k : ℕ) (p q : ℝ[X]) :
    iteratedDeriv k (polynomialCurve p q) 0 =
      ((k.factorial : ℝ) * p.coeff k, (k.factorial : ℝ) * q.coeff k) := by
  rw [iteratedDeriv_polynomialCurve, polynomialCurve, ← coeff_zero_eq_eval_zero,
    ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

end Published3.PlaneCurve
