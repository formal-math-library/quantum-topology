/-
Plane ovals as knots of three-space, for the tests and refutations of conormal tori.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Plane ovals

`KnotContact.ovalKnot a b` runs along `(a cos t, sin t (1 + b cos² t), 0)`: an ellipse for `b = 0`
and a curve with a waist for large `b`.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff Manifold
open Real

/-- The inner product of three-space in coordinates. -/
theorem inner_vec (a b c a' b' c' : ℝ) :
    ⟪(!₂[a, b, c] : (EuclideanSpace ℝ (Fin 3))), !₂[a', b', c']⟫ = a * a' + b * b' + c * c' := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- A unit vector of three-space, recognised from its coordinates. -/
theorem norm_vec_eq_one {a b c : ℝ} (h : a * a + b * b + c * c = 1) :
    ‖(!₂[a, b, c] : (EuclideanSpace ℝ (Fin 3)))‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_vec, h, Real.sqrt_one]

/-- The derivative of a curve of three-space given by coordinates. -/
theorem hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s => (!₂[f s, g s, h s] : (EuclideanSpace ℝ (Fin 3)))) !₂[f', g', h'] t := by
  have h0 : HasDerivAt (fun s => ![f s, g s, h s]) ![f', g', h'] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i <;> simpa
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h0

/-- The curve `(a cos t, sin t (1 + b cos² t), 0)`. -/
def ovalCurve (a b t : ℝ) : (EuclideanSpace ℝ (Fin 3)) :=
  !₂[a * cos t, sin t * (1 + b * cos t ^ 2), 0]

theorem hasDerivAt_ovalCurve (a b t : ℝ) : HasDerivAt (ovalCurve a b)
    !₂[-(a * sin t), cos t * (1 + b * cos t ^ 2) - 2 * b * sin t ^ 2 * cos t, 0] t := by
  have h : HasDerivAt (fun u => sin u * (1 + b * cos u ^ 2))
      (cos t * (1 + b * cos t ^ 2) - 2 * b * sin t ^ 2 * cos t) t :=
    ((hasDerivAt_sin t).mul ((((hasDerivAt_cos t).pow 2).const_mul b).const_add 1)).congr_deriv
      (by simp; ring)
  exact hasDerivAt_vec (((hasDerivAt_cos t).const_mul a).congr_deriv (by ring)) h
    (hasDerivAt_const t 0)

theorem deriv_deriv_ovalCurve (a b t : ℝ) : deriv (deriv (ovalCurve a b)) t =
    !₂[-(a * cos t), -sin t * (1 + b * cos t ^ 2) - 6 * b * sin t * cos t ^ 2
      + 2 * b * sin t ^ 3, 0] := by
  rw [show deriv (ovalCurve a b) = fun u =>
      !₂[-(a * sin u), cos u * (1 + b * cos u ^ 2) - 2 * b * sin u ^ 2 * cos u, 0] from
    funext fun u => (hasDerivAt_ovalCurve a b u).deriv]
  refine (hasDerivAt_vec ((hasDerivAt_sin t).const_mul a).neg
    ((((hasDerivAt_cos t).mul ((((hasDerivAt_cos t).pow 2).const_mul b).const_add 1)).sub
      ((((hasDerivAt_sin t).pow 2).const_mul (2 * b)).mul (hasDerivAt_cos t))).congr_deriv ?_)
    (hasDerivAt_const t 0)).deriv
  simp
  ring

/-- The knot traced by `ovalCurve a b` for `a > 0` and `b ≥ 0`. -/
def ovalKnot (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) : Knot.Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => ovalCurve a b)
    (fun _ => (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.2 fun i => by
        fin_cases i <;> simp only [ovalCurve, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val] <;> fun_prop))
    (fun _ t => by simp [ovalCurve, cos_add_two_pi, sin_add_two_pi])
    (fun _ t h => by
      rw [(hasDerivAt_ovalCurve a b t).deriv] at h
      have hs : sin t = 0 := by simpa [ha.ne'] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have hc : cos t * (1 + b * cos t ^ 2) = 0 := by
        simpa [hs] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      have h1 := sin_sq_add_cos_sq t
      rcases mul_eq_zero.1 hc with h' | h'
      · rw [hs, h'] at h1; norm_num at h1
      · nlinarith [sq_nonneg (cos t)])
    (fun i j s t h => by
      refine ⟨Subsingleton.elim i j, ?_⟩
      have hc : cos s = cos t := by
        simpa [ovalCurve, ha.ne'] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have hy : sin s * (1 + b * cos s ^ 2) = sin t * (1 + b * cos t ^ 2) := by
        simpa [ovalCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      rw [hc] at hy
      have hs : sin s = sin t := mul_right_cancel₀ (by positivity) hy
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj hc hs : (s : Real.Angle) = t)
      exact ⟨k, by linarith⟩)

theorem ovalKnot_apply (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    ovalKnot a b ha hb 0 = ovalCurve a b := rfl

/-- The ellipse with semi-axes two and one. -/
def ellipse : Knot.Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) 1 := ovalKnot 2 0 two_pos le_rfl

theorem ellipse_apply (t : ℝ) : ellipse 0 t = !₂[2 * cos t, sin t, 0] := by
  simp [ellipse, ovalKnot_apply, ovalCurve]

theorem deriv_ellipse (t : ℝ) : deriv (ellipse 0) t = !₂[-(2 * sin t), cos t, 0] := by
  simpa [ellipse, ovalKnot_apply] using (hasDerivAt_ovalCurve 2 0 t).deriv

theorem deriv_deriv_ellipse (t : ℝ) :
    deriv (deriv (ellipse 0)) t = !₂[-(2 * cos t), -sin t, 0] := by
  simpa [ellipse, ovalKnot_apply] using deriv_deriv_ovalCurve 2 0 t

end KnotContact
