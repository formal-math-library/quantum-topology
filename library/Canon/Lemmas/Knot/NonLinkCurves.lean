/-
Closed and open curves in Euclidean 3-space that fail exactly one clause of the definition of a
parametrized knot: a circle run through twice and a helix.
-/
import Canon.Lemmas.Knot.StandardCurves

/-!
# Curves that are not knots

Two explicit curves `ℝ → EuclideanSpace ℝ (Fin 3)`, with the positive facts about them:

* `Knot.doubleCircleCurve`: the plane circle run through twice, `t ↦ (cos 2t, sin 2t, 0)`.  It is
  smooth, `2π`-periodic and has nowhere vanishing velocity, but it is injective only modulo `π`.
* `Knot.helixCurve`: the helix `t ↦ (cos t, sin t, t)`.  It is smooth, injective and has nowhere
  vanishing velocity, but it is not periodic.

A curve with a cusp (the astroid) and a curve with a double point (the lemniscate) are in
`Canon.Lemmas.Knot.StandardCurves`.
-/

open scoped ContDiff

noncomputable section

namespace Knot

/-! ### The circle run through twice -/

/-- The unit circle of the plane `z = 0` run through twice: `t ↦ (cos 2t, sin 2t, 0)`. -/
def doubleCircleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * t), Real.sin (2 * t), 0]

/-- The doubled circle is the plane circle at twice the parameter. -/
theorem doubleCircleCurve_eq (t : ℝ) : doubleCircleCurve t = unknotCurve (2 * t) := rfl

/-- The doubled circle is a smooth curve. -/
theorem contDiff_doubleCircleCurve : ContDiff ℝ ∞ doubleCircleCurve :=
  contDiff_unknotCurve.comp (contDiff_const.mul contDiff_id)

/-- The doubled circle has period `2π` (and already period `π`). -/
theorem periodic_doubleCircleCurve : Function.Periodic doubleCircleCurve (2 * Real.pi) := by
  intro t
  rw [doubleCircleCurve_eq, doubleCircleCurve_eq]
  have h : 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi := by ring
  rw [h, periodic_unknotCurve, periodic_unknotCurve]

/-- The doubled circle takes the same value at parameters that differ by `π`. -/
theorem doubleCircleCurve_add_pi (t : ℝ) : doubleCircleCurve (t + Real.pi) = doubleCircleCurve t := by
  rw [doubleCircleCurve_eq, doubleCircleCurve_eq]
  have h : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
  rw [h, periodic_unknotCurve]

/-- The velocity of the doubled circle at `t` is `(-2 sin 2t, 2 cos 2t, 0)`. -/
theorem hasDerivAt_doubleCircleCurve (t : ℝ) :
    HasDerivAt doubleCircleCurve
      (!₂[-(2 * Real.sin (2 * t)), 2 * Real.cos (2 * t), 0] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_cos_mul 2 t
  · exact hasDerivAt_sin_mul 2 t
  · exact hasDerivAt_const t (0 : ℝ)

/-- The velocity of the doubled circle vanishes nowhere. -/
theorem deriv_doubleCircleCurve_ne_zero (t : ℝ) : deriv doubleCircleCurve t ≠ 0 := by
  rw [(hasDerivAt_doubleCircleCurve t).deriv]
  intro h
  have h0 : -(2 * Real.sin (2 * t)) = 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : 2 * Real.cos (2 * t) = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have := Real.sin_sq_add_cos_sq (2 * t)
  nlinarith

/-- The doubled circle is injective modulo `π`. -/
theorem doubleCircleCurve_injective {s t : ℝ} (h : doubleCircleCurve s = doubleCircleCurve t) :
    ∃ k : ℤ, s - t = k * Real.pi := by
  rw [doubleCircleCurve_eq, doubleCircleCurve_eq] at h
  obtain ⟨k, hk⟩ := unknotCurve_injective h
  exact ⟨k, by linarith⟩

/-- The doubled circle is not injective modulo `2π`: the parameters `0` and `π` have the same
image. -/
theorem doubleCircleCurve_not_injective :
    ¬ ∀ s t, doubleCircleCurve s = doubleCircleCurve t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  intro h
  have h0 : doubleCircleCurve Real.pi = doubleCircleCurve 0 := by
    have := doubleCircleCurve_add_pi 0
    rwa [zero_add] at this
  obtain ⟨k, hk⟩ := h _ _ h0
  have hpi := Real.pi_pos
  have h1 : (2 * (k : ℝ) - 1) * Real.pi = 0 := by linarith
  have h2 : 2 * (k : ℝ) - 1 = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h hpi.ne'
  have h3 : (2 * k - 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

/-! ### The helix -/

/-- The helix `t ↦ (cos t, sin t, t)`. -/
def helixCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos t, Real.sin t, t]

/-- The helix is a smooth curve. -/
theorem contDiff_helixCurve : ContDiff ℝ ∞ helixCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_id

/-- The velocity of the helix at `t` is `(-sin t, cos t, 1)`. -/
theorem hasDerivAt_helixCurve (t : ℝ) :
    HasDerivAt helixCurve (!₂[-Real.sin t, Real.cos t, 1] : EuclideanSpace ℝ (Fin 3)) t := by
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_id t

/-- The velocity of the helix vanishes nowhere. -/
theorem deriv_helixCurve_ne_zero (t : ℝ) : deriv helixCurve t ≠ 0 := by
  rw [(hasDerivAt_helixCurve t).deriv]
  intro h
  have h2 : (1 : ℝ) = 0 := congrFun (congrArg WithLp.ofLp h) 2
  exact one_ne_zero h2

/-- The helix is injective. -/
theorem helixCurve_injective : Function.Injective helixCurve := by
  intro s t h
  exact congrFun (congrArg WithLp.ofLp h) 2

/-- The helix is not periodic: its height increases. -/
theorem not_periodic_helixCurve : ¬ Function.Periodic helixCurve (2 * Real.pi) := by
  intro h
  have h0 := helixCurve_injective (h 0)
  have hpi := Real.pi_pos
  linarith

end Knot
