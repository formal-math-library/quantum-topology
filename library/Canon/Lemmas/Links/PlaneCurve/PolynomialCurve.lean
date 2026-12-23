import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Plane curves with polynomial coordinates

The velocity of a plane curve with polynomial coordinates, and the double points of two such curves:
`Published.PlaneCurve.touchCurve` touches itself at one point, and `Published.PlaneCurve.crossCurve`
passes three times through the origin.
-/

namespace Published.PlaneCurve

open Polynomial

/-- The plane curve with polynomial coordinates `P` and `Q`. -/
noncomputable def polynomialCurve (P Q : ℝ[X]) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[P.eval t, Q.eval t]

/-- The velocity of a curve with polynomial coordinates. -/
theorem deriv_polynomialCurve (P Q : ℝ[X]) :
    deriv (polynomialCurve P Q) = polynomialCurve P.derivative Q.derivative := by
  funext t
  have h : HasDerivAt (fun t => ![P.eval t, Q.eval t])
      ![P.derivative.eval t, Q.derivative.eval t] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> simp [Polynomial.hasDerivAt]
  exact (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 =>
    ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t h).deriv

/-- Two vectors of the plane are linearly independent if and only if their determinant is not
zero. -/
theorem linearIndependent_iff_det_ne_zero {x y : EuclideanSpace ℝ (Fin 2)} :
    LinearIndependent ℝ ![x, y] ↔ x 0 * y 1 - x 1 * y 0 ≠ 0 := by
  rw [← LinearMap.linearIndependent_iff (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap
    (LinearEquiv.ker _)]
  have h : (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap ∘ ![x, y] =
      (!![x 0, x 1; y 0, y 1]).row := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_fin_two_of, isUnit_iff_ne_zero]

/-- A vector and a multiple of it are linearly dependent. -/
theorem not_linearIndependent_smul (x : EuclideanSpace ℝ (Fin 2)) (k : ℝ) :
    ¬ LinearIndependent ℝ ![x, k • x] := by
  rw [LinearIndependent.pair_iff]
  intro h
  simpa using (h k (-1) (by simp)).2

/-- The curve `(t², t (t² - 1)²)`, which touches itself at the point `(1, 0)`. -/
noncomputable def touchCurve : ℝ → EuclideanSpace ℝ (Fin 2) :=
  polynomialCurve (X ^ 2) (X ^ 5 - C 2 * X ^ 3 + X)

/-- The points of `touchCurve`. -/
theorem touchCurve_apply (t : ℝ) : touchCurve t = !₂[t ^ 2, t * (t ^ 2 - 1) ^ 2] := by
  simp only [touchCurve, polynomialCurve, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  ring_nf

/-- The velocity of `touchCurve`. -/
theorem deriv_touchCurve (t : ℝ) :
    deriv touchCurve t = !₂[2 * t, 5 * t ^ 4 - 6 * t ^ 2 + 1] := by
  rw [touchCurve, deriv_polynomialCurve, polynomialCurve]
  simp
  norm_num
  ring

/-- The second derivative of `touchCurve`. -/
theorem deriv_two_touchCurve (t : ℝ) : deriv^[2] touchCurve t = !₂[2, 20 * t ^ 3 - 12 * t] := by
  rw [Function.iterate_succ_apply, Function.iterate_one, touchCurve, deriv_polynomialCurve,
    deriv_polynomialCurve, polynomialCurve]
  simp
  norm_num
  ring

/-- The only double point of `touchCurve` is at the parameters `1` and `-1`. -/
theorem eq_of_touchCurve_eq {s t : ℝ} (hst : s ≠ t) (h : touchCurve s = touchCurve t) :
    s = -t ∧ t ^ 2 = 1 := by
  rw [touchCurve_apply, touchCurve_apply] at h
  have h1 : s ^ 2 = t ^ 2 := congrArg (· 0) h
  have h2 : s * (s ^ 2 - 1) ^ 2 = t * (t ^ 2 - 1) ^ 2 := congrArg (· 1) h
  have hs := (sq_eq_sq_iff_eq_or_eq_neg.1 h1).resolve_left hst
  refine ⟨hs, ?_⟩
  rw [h1, ← sub_eq_zero, ← sub_mul] at h2
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hst)))

/-- The curve `(t³ - t, t (t³ - t))`, which passes through the origin for `t = -1`, `0` and `1`. -/
noncomputable def crossCurve : ℝ → EuclideanSpace ℝ (Fin 2) :=
  polynomialCurve (X ^ 3 - X) (X ^ 4 - X ^ 2)

/-- The points of `crossCurve`. -/
theorem crossCurve_apply (t : ℝ) : crossCurve t = !₂[t ^ 3 - t, t * (t ^ 3 - t)] := by
  simp only [crossCurve, polynomialCurve, eval_sub, eval_pow, eval_X]
  ring_nf

/-- The velocity of `crossCurve`. -/
theorem deriv_crossCurve (t : ℝ) :
    deriv crossCurve t = !₂[3 * t ^ 2 - 1, 4 * t ^ 3 - 2 * t] := by
  rw [crossCurve, deriv_polynomialCurve, polynomialCurve]
  simp
  norm_num

/-- The curve `crossCurve` is immersed. -/
theorem deriv_crossCurve_ne_zero (t : ℝ) : deriv crossCurve t ≠ 0 := fun h => by
  rw [deriv_crossCurve] at h
  have h2 : 3 * t ^ 2 - 1 = 0 := congrArg (· 0) h
  have h3 : 4 * t ^ 3 - 2 * t = 0 := congrArg (· 1) h
  have h4 : t * (3 * t ^ 2 - 1) = 0 := by rw [h2, mul_zero]
  have h5 : t = 0 := by linarith
  norm_num [h5] at h2

/-- The curve `crossCurve` passes through the origin at the parameters `-1`, `0` and `1`. -/
theorem crossCurve_eq_zero_iff {t : ℝ} : crossCurve t = 0 ↔ t = -1 ∨ t = 0 ∨ t = 1 := by
  rw [crossCurve_apply]
  constructor
  · intro h
    have ht : t ^ 3 - t = 0 := congrArg (· 0) h
    have : (t + 1) * t * (t - 1) = 0 := by linarith
    simpa [or_assoc, add_eq_zero_iff_eq_neg, sub_eq_zero] using this
  · rintro (rfl | rfl | rfl) <;> ext i <;> fin_cases i <;> norm_num

/-- Every double point of `crossCurve` is the origin. -/
theorem crossCurve_eq_zero_of_eq {s t : ℝ} (hst : s ≠ t) (h : crossCurve s = crossCurve t) :
    crossCurve t = 0 := by
  rw [crossCurve_apply, crossCurve_apply] at h
  have h2 : s ^ 3 - s = t ^ 3 - t := congrArg (· 0) h
  have h3 : s * (s ^ 3 - s) = t * (t ^ 3 - t) := congrArg (· 1) h
  rw [h2, ← sub_eq_zero, ← sub_mul] at h3
  have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hst)
  rw [crossCurve_apply, h4, mul_zero]
  ext i
  fin_cases i <;> rfl

/-- Any two branches of `crossCurve` that meet are transverse. -/
theorem linearIndependent_deriv_crossCurve {s t : ℝ} (hst : s ≠ t)
    (h : crossCurve s = crossCurve t) :
    LinearIndependent ℝ ![deriv crossCurve s, deriv crossCurve t] := by
  have ht := crossCurve_eq_zero_of_eq hst h
  rw [linearIndependent_iff_det_ne_zero, deriv_crossCurve, deriv_crossCurve]
  rcases crossCurve_eq_zero_iff.1 (h.trans ht) with rfl | rfl | rfl <;>
    rcases crossCurve_eq_zero_iff.1 ht with rfl | rfl | rfl <;>
    first | exact absurd rfl hst | norm_num

/-- Exactly three parameters of `crossCurve` have the origin as their image. -/
theorem ncard_crossCurve_preimage : (crossCurve ⁻¹' {0}).ncard = 3 := by
  have h : crossCurve ⁻¹' {0} = {-1, 0, 1} := by
    ext t
    simp [crossCurve_eq_zero_iff]
  rw [h, Set.ncard_eq_three]
  exact ⟨-1, 0, 1, by norm_num, by norm_num, by norm_num, rfl⟩

end Published.PlaneCurve
