/-
The framing of a knot, turned about the knot.
-/
import Canon.Lemmas.Knot.FramedTwist
import Canon.Published3.Knot.CableDisplacement

/-!
# Turned framings

The `(p, q)`-cable of a framed knot runs `p` times along the knot and is displaced by the vector of
the framing, which turns `q` times about the knot meanwhile.  This vector is a smooth function of
the parameter with period `2π`, and it keeps the laps apart when `p` and `q` are coprime.

## Main results

* `Published3.Links.TurnedFraming.turnedFraming_eq`: the turned vector as a rotation.
* `Published3.Links.TurnedFraming.turnedFraming_sub_ne`: the laps are kept apart.
-/

noncomputable section

open Real
open scoped ContDiff InnerProductSpace

namespace Published3.Links.TurnedFraming

variable (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) {p q : ℤ}

/-- The turned framing is the part of the framing orthogonal to the knot, rotated about the
velocity. -/
theorem turnedFraming_eq (α t : ℝ) :
    turnedFraming K α t = Knot.normalRot (deriv (K.toFun 0) t)
      (Knot.normalPart (deriv (K.toFun 0) t) (K.framing 0 t)) α := by
  have h : (ℝ ∙ deriv (K.toFun 0) t)ᗮ.starProjection (K.framing 0 t) =
      Knot.normalPart (deriv (K.toFun 0) t) (K.framing 0 t) := by
    rw [Submodule.starProjection_orthogonal', Knot.normalPart, real_inner_self_eq_norm_sq,
      real_inner_comm]
    simp [Submodule.starProjection_singleton]
  simp only [turnedFraming, h, Knot.normalRot, Knot.normalQuarter, Knot.cross_eq_crossProduct]

/-- The velocity of the knot is smooth. -/
theorem contDiff_deriv : ContDiff ℝ ∞ (deriv (K.toFun 0)) :=
  (contDiff_infty_iff_deriv.1 (K.toLink.contDiff 0)).2

/-- The velocity of the knot is periodic. -/
theorem periodic_deriv : Function.Periodic (deriv (K.toFun 0)) (2 * π) := fun t => by
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · t) (funext (K.toLink.periodic 0))

/-- The turned framing along the laps is smooth. -/
theorem contDiff_turnedFraming :
    ContDiff ℝ ∞ fun θ : ℝ => turnedFraming K (q * θ) (p * θ) := by
  have h (r : ℤ) : ContDiff ℝ ∞ fun θ : ℝ => (r : ℝ) * θ := contDiff_const.mul contDiff_id
  simp only [turnedFraming_eq]
  exact Knot.contDiff_normalRot ((contDiff_deriv K).comp (h p))
    (Knot.contDiff_normalPart ((contDiff_deriv K).comp (h p)) ((K.contDiff_framing' 0).comp (h p))
      fun θ => K.toLink.deriv_ne_zero 0 _) (h q) fun θ => K.toLink.deriv_ne_zero 0 _

/-- After whole turns of the angle and whole laps the turned framing is the same. -/
theorem turnedFraming_add (α t : ℝ) (m k : ℤ) :
    turnedFraming K (α + m * (2 * π)) (t + k * (2 * π)) = turnedFraming K α t := by
  rw [turnedFraming_eq, turnedFraming_eq, (periodic_deriv K).int_mul k t,
    (K.periodic_framing' 0).int_mul k t, Knot.normalRot_add_int_mul]

/-- The turned framing along the laps is periodic. -/
theorem periodic_turnedFraming :
    Function.Periodic (fun θ : ℝ => turnedFraming K (q * θ) (p * θ)) (2 * π) := fun θ => by
  simp only [mul_add]
  exact turnedFraming_add K _ _ q p

/-- **The laps are kept apart.**  At one point of the knot the vectors of two different laps do not
differ by a vector tangent to the knot. -/
theorem turnedFraming_sub_ne (hpq : IsCoprime p q) {s t : ℝ}
    (h : K.toFun 0 (p * s) = K.toFun 0 (p * t)) (hst : ¬ ∃ k : ℤ, s - t = k * (2 * π)) (c : ℝ) :
    turnedFraming K (q * s) (p * s) - turnedFraming K (q * t) (p * t) ≠
      c • deriv (K.toFun 0) (p * t) := by
  intro hc
  obtain ⟨-, k, hk⟩ := K.toLink.injective h
  have e := turnedFraming_add K (q * s) (p * t) 0 k
  rw [Int.cast_zero, zero_mul, add_zero, ← hk, add_sub_cancel] at e
  have hT := K.toLink.deriv_ne_zero 0 (p * t)
  rw [e, turnedFraming_eq, turnedFraming_eq] at hc
  set T := deriv (K.toFun 0) (p * t)
  set ν := Knot.normalPart T (K.framing 0 (p * t))
  have hν : ⟪ν, T⟫_ℝ = 0 := Knot.inner_normalPart hT _
  have hν' : ⟪ν, ν⟫_ℝ ≠ 0 := inner_self_ne_zero.2
    (Knot.normalPart_ne_zero fun c => K.not_tangent' 0 _ c)
  have h0 : ⟪ν, Knot.normalQuarter T ν⟫_ℝ = 0 := by
    rw [real_inner_comm, Knot.inner_normalQuarter_right]
  have h1 := congrArg (⟪ν, ·⟫_ℝ) hc
  have h2 := congrArg (⟪Knot.normalQuarter T ν, ·⟫_ℝ) hc
  simp only [inner_sub_right, Knot.inner_normalRot_right, inner_smul_right, hν, h0,
    Knot.inner_normalQuarter_left, Knot.inner_normalQuarter_right,
    Knot.inner_normalQuarter_self hT hν, mul_zero, add_zero, zero_add, ← sub_mul] at h1 h2
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
    (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hν'))
    (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hν')))
  obtain ⟨a, b, hab⟩ := hpq
  have hab' : (a : ℝ) * p + b * q = 1 := by exact_mod_cast hab
  refine hst ⟨a * k + b * m, ?_⟩
  push_cast
  linear_combination (-(s - t)) * hab' + a * hk + b * hm

end Published3.Links.TurnedFraming
