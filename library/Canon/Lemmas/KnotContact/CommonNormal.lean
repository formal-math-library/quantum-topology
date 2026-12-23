/-
A knot of three-space with a line that is normal to it at three points, for the tests of conormal
tori.
-/
import Canon.Lemmas.KnotContact.Oval

/-!
# A knot with a common normal at three points

The knot runs along `(2√2 sin t (1 - cos t), sin t (1 + 2 cos t), √3 (1 - cos t) (1 + 2 cos t))`. It
meets the first axis at right angles at the parameters `0` and `± 2π/3`. Four segments are normal to
it at both ends: those between these three points, and the one from the point of parameter `0` to
that of parameter `π`.

## Main definitions

* `FurtherNotions.CommonNormal.knot`: the knot.

## Main results

* `FurtherNotions.CommonNormal.cos_eq_of_inner_eq_zero`: the segments that are normal to it at both
  ends.
-/

noncomputable section

namespace FurtherNotions.CommonNormal

open scoped RealInnerProductSpace ContDiff Manifold
open Real KnotContact

/-- The curve with a common normal at three points. -/
def curve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * √2 * (sin t * (1 - cos t)), sin t * (1 + 2 * cos t),
    √3 * ((1 - cos t) * (1 + 2 * cos t))]

/-- Its velocity. -/
def velocity (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * √2 * ((1 - cos t) * (1 + 2 * cos t)), 4 * cos t ^ 2 + cos t - 2,
    √3 * (sin t * (4 * cos t - 1))]

/-- Its acceleration. -/
def acceleration (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * √2 * (sin t * (4 * cos t - 1)), -(sin t * (8 * cos t + 1)),
    √3 * (8 * cos t ^ 2 - cos t - 4)]

theorem hasDerivAt_curve (t : ℝ) : HasDerivAt curve (velocity t) t := by
  have h := sin_sq_add_cos_sq t
  refine hasDerivAt_vec
    ((((hasDerivAt_sin t).mul ((hasDerivAt_cos t).const_sub 1))).const_mul _ |>.congr_deriv ?_)
    (((hasDerivAt_sin t).mul (((hasDerivAt_cos t).const_mul 2).const_add 1)).congr_deriv ?_)
    ((((((hasDerivAt_cos t).const_sub 1)).mul
      (((hasDerivAt_cos t).const_mul 2).const_add 1))).const_mul _ |>.congr_deriv ?_)
  · linear_combination 2 * √2 * h
  · linear_combination -2 * h
  · ring

theorem hasDerivAt_velocity (t : ℝ) : HasDerivAt velocity (acceleration t) t := by
  have h := sin_sq_add_cos_sq t
  refine hasDerivAt_vec
    ((((((hasDerivAt_cos t).const_sub 1)).mul
      (((hasDerivAt_cos t).const_mul 2).const_add 1))).const_mul _ |>.congr_deriv ?_)
    ((((((hasDerivAt_cos t).pow 2).const_mul 4).add (hasDerivAt_cos t)).sub_const 2).congr_deriv ?_)
    ((((hasDerivAt_sin t).mul (((hasDerivAt_cos t).const_mul 4).sub_const 1))).const_mul _
      |>.congr_deriv ?_)
  · ring
  · simp
    ring
  · linear_combination -4 * √3 * h

/-- The curve meets the first axis at the origin and on both sides of it. -/
theorem curve_eq {t : ℝ} (h : cos t = 1 ∨ cos t = -1 / 2) :
    curve t = !₂[3 * √2 * sin t, 0, 0] := by
  have h3 : (1 - cos t) * (1 + 2 * cos t) = 0 := by rcases h with h | h <;> rw [h] <;> norm_num
  have h2 : sin t * (1 + 2 * cos t) = 0 := by
    rcases h with h | h
    · simp [show sin t = 0 by simpa [h] using sin_sq t]
    · rw [h]
      norm_num
  rw [curve, h2, h3, mul_zero]
  congr 2
  linear_combination -√2 * h2

/-- The knot that the curve traces. -/
def knot : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => curve)
    (fun _ => (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.2 fun i => by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val] <;> fun_prop))
    (fun _ t => by simp [curve, cos_add_two_pi, sin_add_two_pi])
    (fun _ t h => by
      rw [(hasDerivAt_curve t).deriv] at h
      have h1 : 1 - cos t = 0 ∨ 1 + 2 * cos t = 0 := by
        simpa [velocity] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h2 : 4 * cos t ^ 2 + cos t - 2 = 0 := by
        simpa [velocity] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      rcases h1 with h1 | h1 <;> nlinarith)
    (fun i j s t h => by
      refine ⟨Subsingleton.elim i j, ?_⟩
      have h1 : sin s * (1 - cos s) = sin t * (1 - cos t) := by
        simpa [curve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      have h2 : sin s * (1 + 2 * cos s) = sin t * (1 + 2 * cos t) := by
        simpa [curve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      have h3 : (1 - cos s) * (1 + 2 * cos s) = (1 - cos t) * (1 + 2 * cos t) := by
        simpa [curve] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
      have hs : sin s = sin t := by linear_combination (2 * h1 + h2) / 3
      have hc : cos s = cos t := by
        have h4 := sin_sq_add_cos_sq s
        rw [hs] at h4
        linear_combination h3 + 2 * h4 - 2 * sin_sq_add_cos_sq t
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj hc hs : (s : Real.Angle) = t)
      exact ⟨k, by linarith⟩)

theorem knot_apply : knot 0 = curve := rfl

theorem deriv_knot : deriv (knot 0) = velocity :=
  funext fun t => (hasDerivAt_curve t).deriv

theorem deriv_deriv_knot : deriv (deriv (knot 0)) = acceleration := by
  rw [deriv_knot]
  exact funext fun t => (hasDerivAt_velocity t).deriv

/-- **The segments that are normal to the knot at both ends.** -/
theorem cos_eq_of_inner_eq_zero {s t : ℝ} (hne : curve s ≠ curve t)
    (h1 : ⟪curve s - curve t, velocity s⟫ = 0) (h2 : ⟪curve s - curve t, velocity t⟫ = 0) :
    (cos s = 1 ∧ cos t = -1) ∨ (cos s = -1 ∧ cos t = 1) ∨ (cos s = 1 ∧ cos t = -1 / 2) ∨
      (cos s = -1 / 2 ∧ cos t = 1) ∨ (cos s = -1 / 2 ∧ cos t = -1 / 2 ∧ sin t = -sin s) := by
  have r2 : √2 ^ 2 = 2 := sq_sqrt zero_le_two
  have r3 : √3 ^ 2 = 3 := sq_sqrt zero_le_three
  have es := sin_sq_add_cos_sq s
  have et := sin_sq_add_cos_sq t
  have hst : ¬ (cos s = cos t ∧ sin s = sin t) := fun h => hne (by simp [curve, h])
  rw [inner_sub_left, curve, curve, velocity, inner_vec, inner_vec] at h1 h2
  generalize cos s = c at *
  generalize sin s = a at *
  generalize cos t = d at *
  generalize sin t = b at *
  have e1 : 8 * ((a * (1 - c) - b * (1 - d)) * ((1 - c) * (1 + 2 * c))) +
      (a * (1 + 2 * c) - b * (1 + 2 * d)) * (4 * c ^ 2 + c - 2) +
      3 * (((1 - c) * (1 + 2 * c) - (1 - d) * (1 + 2 * d)) * (a * (4 * c - 1))) = 0 := by
    linear_combination h1 - 4 * (a * (1 - c) - b * (1 - d)) * ((1 - c) * (1 + 2 * c)) * r2 -
      ((1 - c) * (1 + 2 * c) - (1 - d) * (1 + 2 * d)) * (a * (4 * c - 1)) * r3
  have e2 : 8 * ((a * (1 - c) - b * (1 - d)) * ((1 - d) * (1 + 2 * d))) +
      (a * (1 + 2 * c) - b * (1 + 2 * d)) * (4 * d ^ 2 + d - 2) +
      3 * (((1 - c) * (1 + 2 * c) - (1 - d) * (1 + 2 * d)) * (b * (4 * d - 1))) = 0 := by
    linear_combination h2 - 4 * (a * (1 - c) - b * (1 - d)) * ((1 - d) * (1 + 2 * d)) * r2 -
      ((1 - c) * (1 + 2 * c) - (1 - d) * (1 + 2 * d)) * (b * (4 * d - 1)) * r3
  have e3 : (1 - c * d - a * b) * (a * (1 - d) + b * (1 - c)) = 0 := by
    linear_combination e1 / 6 - e2 / 6 + b * (d - 1) * es + a * (c - 1) * et
  have h0 : a * (1 - d) + b * (1 - c) = 0 := (mul_eq_zero.1 e3).resolve_left fun h => hst (by
    constructor <;> nlinarith [sq_nonneg (c - d), sq_nonneg (a - b)])
  have h3 : (1 - c) * ((1 - d) * (c - d)) = 0 := by
    linear_combination (a * (1 - d) - b * (1 - c)) / 2 * h0 - (1 - d) ^ 2 / 2 * es +
      (1 - c) ^ 2 / 2 * et
  rcases mul_eq_zero.1 h3 with h | h
  · obtain rfl : c = 1 := by linarith
    obtain rfl : a = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination es)
    have h4 : b * (1 + 2 * d) = 0 := by linear_combination -e1 / 3
    rcases mul_eq_zero.1 h4 with rfl | h4
    · have : (d - 1) * (d + 1) = 0 := by linear_combination et
      rcases mul_eq_zero.1 this with h5 | h5
      · exact absurd ⟨by linarith, rfl⟩ hst
      · exact .inl ⟨rfl, by linarith⟩
    · exact .inr (.inr (.inl ⟨rfl, by linarith⟩))
  rcases mul_eq_zero.1 h with h | h
  · obtain rfl : d = 1 := by linarith
    obtain rfl : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination et)
    have h4 : a * (1 + 2 * c) = 0 := by linear_combination e2 / 3
    rcases mul_eq_zero.1 h4 with rfl | h4
    · have : (c - 1) * (c + 1) = 0 := by linear_combination es
      rcases mul_eq_zero.1 this with h5 | h5
      · exact absurd ⟨by linarith, rfl⟩ hst
      · exact .inr (.inl ⟨by linarith, rfl⟩)
    · exact .inr (.inr (.inr (.inl ⟨by linarith, rfl⟩)))
  · obtain rfl : d = c := by linarith
    by_cases hc : 1 - d = 0
    · obtain rfl : d = 1 := by linarith
      have ha : a = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination es)
      have hb : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination et)
      exact absurd ⟨rfl, ha.trans hb.symm⟩ hst
    obtain rfl : b = -a := by
      have : (1 - d) * (a + b) = 0 := by linear_combination h0
      linarith [(mul_eq_zero.1 this).resolve_left hc]
    have h4 : a * ((1 + 2 * d) * (12 * d ^ 2 - 15 * d + 6)) = 0 := by linear_combination e1 / 2
    rcases mul_eq_zero.1 h4 with rfl | h4
    · exact absurd ⟨rfl, by simp⟩ hst
    · have h5 := (mul_eq_zero.1 h4).resolve_right (by nlinarith [sq_nonneg (8 * d - 5)])
      exact .inr (.inr (.inr (.inr ⟨by linarith, by linarith, rfl⟩)))

end FurtherNotions.CommonNormal
