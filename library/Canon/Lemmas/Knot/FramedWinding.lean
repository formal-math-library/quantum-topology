/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Braid.AngularForm

/-!
# The number of twists between two fields on one link, as a winding integral

Two framed links of Euclidean three-space with the same curves differ by full twists of the
field.  The number of twists on a component is the winding number of the field of the first in
the normal frame of the second, and so it is an integral of an angular velocity.

## Main results

* `Knot.Link.AngularForm.deriv_eq_angVel_of_polar`: the derivative of a polar angle of a plane
  curve is its angular velocity.
* `Knot.Link.AngularForm.exists_polar_angle_integral`: a closed plane curve that avoids the origin
  has a polar angle, and over a period the integral of the angular velocity is the advance of the
  angle.
* `Knot.Link.AngularForm.angVel_comp`: the angular velocity under a change of the parameter and of
  the signs of the coordinates.
* `Knot.FramedLink.exists_isotopic_twist_integral`: two framed links on the same curves differ
  by twists whose numbers are winding integrals.
-/

open Real
open scoped ContDiff Manifold InnerProductSpace Topology

namespace Knot

namespace Link

namespace AngularForm

variable {x y : ℝ → ℝ}

/-- The derivative of a polar angle of a plane curve that avoids the origin is the angular
velocity of the curve. -/
theorem deriv_eq_angVel_of_polar {Θ : ℝ → ℝ} (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (hΘ : Differentiable ℝ Θ) (hN : ∀ t, 0 < x t ^ 2 + y t ^ 2)
    (hpolar : ∀ t, x t = √(x t ^ 2 + y t ^ 2) * cos (Θ t) ∧
      y t = √(x t ^ 2 + y t ^ 2) * sin (Θ t)) (t : ℝ) :
    deriv Θ t = angVel x y t := by
  have hr : DifferentiableAt ℝ (fun t => √(x t ^ 2 + y t ^ 2)) t :=
    (((hx t).pow 2).add ((hy t).pow 2)).sqrt (hN t).ne'
  have hdx : deriv x t = deriv (fun t => √(x t ^ 2 + y t ^ 2)) t * cos (Θ t) +
      √(x t ^ 2 + y t ^ 2) * (-sin (Θ t) * deriv Θ t) := by
    have e : x = fun t => √(x t ^ 2 + y t ^ 2) * cos (Θ t) := funext fun t => (hpolar t).1
    calc deriv x t = deriv (fun t => √(x t ^ 2 + y t ^ 2) * cos (Θ t)) t :=
          congrArg (fun f => deriv f t) e
      _ = _ := (hr.hasDerivAt.mul (hΘ t).hasDerivAt.cos).deriv
  have hdy : deriv y t = deriv (fun t => √(x t ^ 2 + y t ^ 2)) t * sin (Θ t) +
      √(x t ^ 2 + y t ^ 2) * (cos (Θ t) * deriv Θ t) := by
    have e : y = fun t => √(x t ^ 2 + y t ^ 2) * sin (Θ t) := funext fun t => (hpolar t).2
    calc deriv y t = deriv (fun t => √(x t ^ 2 + y t ^ 2) * sin (Θ t)) t :=
          congrArg (fun f => deriv f t) e
      _ = _ := (hr.hasDerivAt.mul (hΘ t).hasDerivAt.sin).deriv
  obtain ⟨h1, h2⟩ := hpolar t
  rw [angVel, eq_div_iff (hN t).ne', hdx, hdy]
  generalize deriv (fun t => √(x t ^ 2 + y t ^ 2)) t = R' at *
  generalize √(x t ^ 2 + y t ^ 2) = R at *
  linear_combination (deriv Θ t * (x t + R * cos (Θ t)) -
    (R' * sin (Θ t) + R * (cos (Θ t) * deriv Θ t))) * h1 +
    (deriv Θ t * (y t + R * sin (Θ t)) +
      (R' * cos (Θ t) + R * (-sin (Θ t) * deriv Θ t))) * h2

/-- The polar angle of a closed plane curve that avoids the origin, with the integral of the
angular velocity: there is a smooth function `Θ` such that the point of parameter `t` lies at the
angle `Θ t`; over a period `Θ` advances by an integer number `k` of full turns, and the integral
of the angular velocity over a period is `k` full turns. -/
theorem exists_polar_angle_integral (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hxp : Function.Periodic x (2 * π)) (hyp : Function.Periodic y (2 * π))
    (hN : ∀ t, 0 < x t ^ 2 + y t ^ 2) :
    ∃ (Θ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ Θ ∧ (∀ t, Θ (t + 2 * π) = Θ t + k * (2 * π)) ∧
      (∀ t, x t = √(x t ^ 2 + y t ^ 2) * cos (Θ t) ∧ y t = √(x t ^ 2 + y t ^ 2) * sin (Θ t)) ∧
      ∫ t in (0 : ℝ)..2 * π, angVel x y t = k * (2 * π) := by
  obtain ⟨Θ, k, hΘ, hΘper, hpolar⟩ := exists_polar_angle hx hy hxp hyp hN
  refine ⟨Θ, k, hΘ, hΘper, hpolar, ?_⟩
  have hΘd : Differentiable ℝ Θ := hΘ.differentiable (by simp)
  have hd : ∀ t, HasDerivAt Θ (angVel x y t) t := fun t => by
    rw [← deriv_eq_angVel_of_polar (hx.differentiable (by simp)) (hy.differentiable (by simp)) hΘd
      hN hpolar t]
    exact (hΘd t).hasDerivAt
  have hc : Continuous (angVel x y) := (contDiff_angVel hx hy hN).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  have h := hΘper 0
  rw [zero_add] at h
  rw [h]
  ring

/-- The angular velocity of a plane curve under a change of the parameter, a common change of
sign of the coordinates and a change of sign of the second coordinate. -/
theorem angVel_comp {x' y' g : ℝ → ℝ} {e σ s : ℝ} (he : e ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (hdx : deriv x' s = e * (deriv x (g s) * deriv g s))
    (hdy : deriv y' s = e * σ * (deriv y (g s) * deriv g s))
    (hx : x' s = e * x (g s)) (hy : y' s = e * σ * y (g s)) :
    angVel x' y' s = σ * deriv g s * angVel x y (g s) := by
  have e1 : (e * x (g s)) ^ 2 + (e * σ * y (g s)) ^ 2 = x (g s) ^ 2 + y (g s) ^ 2 := by
    linear_combination (x (g s) ^ 2 + σ ^ 2 * y (g s) ^ 2) * he + y (g s) ^ 2 * hσ
  have e2 : e * x (g s) * (e * σ * (deriv y (g s) * deriv g s)) -
      e * σ * y (g s) * (e * (deriv x (g s) * deriv g s)) =
      σ * deriv g s * (x (g s) * deriv y (g s) - y (g s) * deriv x (g s)) := by
    linear_combination (σ * deriv g s * (x (g s) * deriv y (g s) - y (g s) * deriv x (g s))) * he
  rw [angVel, angVel, hdx, hdy, hx, hy, e1, e2, mul_div_assoc]

end AngularForm

end Link

namespace FramedLink

variable {n : ℕ}

/-- **Two framed links on the same link differ by twists, counted by a winding integral.**  If
the framed links `K` and `K'` have the same curves, then `K` is isotopic to `K'` with `k i` more
twists on the component `i`, where `k i` full turns is the integral over a period of the angular
velocity of the field of `K` in the frame of the normal plane given by the normal part of the
field of `K'` and its quarter turn about the velocity. -/
theorem exists_isotopic_twist_integral (K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, K.toFun i t = K'.toFun i t) :
    ∃ k : Fin n → ℤ, K.IsotopicB (K'.twist k) ∧
      ∀ i, ∫ t in (0 : ℝ)..2 * π, Link.AngularForm.angVel
        (fun t => ⟪K.framing i t, normalPart (deriv (K'.toFun i) t) (K'.framing i t)⟫_ℝ)
        (fun t => ⟪K.framing i t, normalQuarter (deriv (K'.toFun i) t)
          (normalPart (deriv (K'.toFun i) t) (K'.framing i t))⟫_ℝ) t = k i * (2 * π) := by
  have hcomp : ∀ i, ∃ (φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧
      (∀ t, φ (t + 2 * π) = φ t + k * (2 * π)) ∧
      (∀ t, 0 < ⟪K.framing i t, normalRot (deriv (K'.toFun i) t)
        (normalPart (deriv (K'.toFun i) t) (K'.framing i t)) (φ t)⟫_ℝ) ∧
      ∫ t in (0 : ℝ)..2 * π, Link.AngularForm.angVel
        (fun t => ⟪K.framing i t, normalPart (deriv (K'.toFun i) t) (K'.framing i t)⟫_ℝ)
        (fun t => ⟪K.framing i t, normalQuarter (deriv (K'.toFun i) t)
          (normalPart (deriv (K'.toFun i) t) (K'.framing i t))⟫_ℝ) t = k * (2 * π) := by
    intro i
    have hfun : K.toFun i = K'.toFun i := funext (hL i)
    have ha : ContDiff ℝ ∞ fun t =>
        ⟪K.framing i t, normalPart (deriv (K'.toFun i) t) (K'.framing i t)⟫_ℝ :=
      (K.contDiff_framing i).inner ℝ (K'.contDiff_normalPart_framing i)
    have hb : ContDiff ℝ ∞ fun t => ⟪K.framing i t, normalQuarter (deriv (K'.toFun i) t)
        (normalPart (deriv (K'.toFun i) t) (K'.framing i t))⟫_ℝ :=
      (K.contDiff_framing i).inner ℝ (contDiff_normalQuarter (K'.contDiff_deriv_toFun i)
        (K'.contDiff_normalPart_framing i) (K'.deriv_toFun_ne_zero i))
    have hap : Function.Periodic (fun t =>
        ⟪K.framing i t, normalPart (deriv (K'.toFun i) t) (K'.framing i t)⟫_ℝ)
        (2 * π) := by
      intro t
      simp only [K.periodic_framing i t, K'.periodic_framing i t, K'.periodic_deriv_toFun i t]
    have hbp : Function.Periodic (fun t => ⟪K.framing i t,
        normalQuarter (deriv (K'.toFun i) t)
          (normalPart (deriv (K'.toFun i) t) (K'.framing i t))⟫_ℝ) (2 * π) := by
      intro t
      simp only [K.periodic_framing i t, K'.periodic_framing i t, K'.periodic_deriv_toFun i t]
    have hN : ∀ t, 0 <
        ⟪K.framing i t, normalPart (deriv (K'.toFun i) t) (K'.framing i t)⟫_ℝ ^ 2 +
          ⟪K.framing i t, normalQuarter (deriv (K'.toFun i) t)
            (normalPart (deriv (K'.toFun i) t) (K'.framing i t))⟫_ℝ ^ 2 := by
      intro t
      have hT := K'.deriv_toFun_ne_zero i t
      have hν' := K'.inner_normalPart_framing i t
      have hν'T : ⟪deriv (K'.toFun i) t,
          normalPart (deriv (K'.toFun i) t) (K'.framing i t)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact hν'
      have hJT : ⟪deriv (K'.toFun i) t, normalQuarter (deriv (K'.toFun i) t)
          (normalPart (deriv (K'.toFun i) t) (K'.framing i t))⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact inner_normalQuarter_left _ _
      have hν : ⟪normalPart (deriv (K'.toFun i) t) (K.framing i t),
          deriv (K'.toFun i) t⟫_ℝ = 0 := inner_normalPart hT _
      have hν0 : normalPart (deriv (K'.toFun i) t) (K.framing i t) ≠ 0 := by
        refine normalPart_ne_zero fun c => ?_
        rw [← hfun]
        exact K.not_tangent i t c
      rw [← inner_normalPart_of_inner_eq_zero hν'T (K.framing i t),
        ← inner_normalPart_of_inner_eq_zero hJT (K.framing i t),
        inner_sq_add_inner_normalQuarter_sq hT hν hν']
      exact mul_pos (real_inner_self_pos.2 hν0)
        (real_inner_self_pos.2 (K'.normalPart_framing_ne_zero i t))
    obtain ⟨Θ, k, hΘ, hΘper, hpolar, hint⟩ :=
      Link.AngularForm.exists_polar_angle_integral ha hb hap hbp hN
    refine ⟨Θ, k, hΘ, hΘper, fun t => ?_, hint⟩
    obtain ⟨h1, h2⟩ := hpolar t
    rw [inner_normalRot_right]
    have hr := Real.sqrt_pos.2 (hN t)
    have hcs := Real.cos_sq_add_sin_sq (Θ t)
    have key : ∀ A B c s r : ℝ, A = r * c → B = r * s → c ^ 2 + s ^ 2 = 1 → 0 < r →
        0 < c * A + s * B := by
      intro A B c s r hA hB hcs hr
      have h3 : c * (r * c) + s * (r * s) = r * (c ^ 2 + s ^ 2) := by ring
      rw [hA, hB, h3, hcs, mul_one]
      exact hr
    exact key _ _ _ _ _ h1 h2 hcs hr
  choose φ k hφ hφper hpos hint using hcomp
  refine ⟨k, ?_, hint⟩
  have h1 : K.IsotopicB (K'.turn φ hφ fun i => ⟨k i, hφper i⟩) :=
    isotopic_turn_of_inner_pos K' K hL hφ _ hpos
  exact h1.trans (K'.isotopic_turn_turn hφ _ _ _ k hφper fun i t => by ring)

end FramedLink

end Knot
