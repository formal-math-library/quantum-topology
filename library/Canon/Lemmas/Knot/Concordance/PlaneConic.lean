/-
The level curves of a definite quadratic form on the plane.
-/
import Canon.Lemmas.Knot.FlatDisc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Level curves of a definite quadratic form on the plane

Let `q (t, u) = α t ^ 2 + 2 β t u + γ u ^ 2` be a definite quadratic form on the plane:
`α γ - β ^ 2 > 0`.  Its level `q = 2 η`, for `η` of the sign of `α`, is an ellipse.  This file
gives an explicit parametrization `PlaneConic.point α β γ η` of this ellipse by the circle
`ℝ / 2π`, which runs in the direction of the Hamiltonian vector field
`(∂(q/2)/∂u, -∂(q/2)/∂t)` of `q / 2`.

## Main definitions and results

* `PlaneConic.point α β γ η θ`: the point of parameter `θ` of the ellipse.
* `PlaneConic.quad_point`: it lies on the level `q = 2 η`.
* `PlaneConic.exists_point_eq`: every point of the level is of this form.
* `PlaneConic.exists_int_of_point_eq`: the parametrization is injective on the circle.
* `PlaneConic.hasDerivAt_point`: the velocity is `1 / √(α γ - β ^ 2)` times the Hamiltonian
  vector.
-/

open scoped ContDiff

noncomputable section

namespace PlaneConic

variable {α β γ η : ℝ}

/-- The point of parameter `θ` of the ellipse `α t ^ 2 + 2 β t u + γ u ^ 2 = 2 η`. -/
def point (α β γ η θ : ℝ) : ℝ × ℝ :=
  (√(2 * η / α) * (Real.cos θ + β / √(α * γ - β ^ 2) * Real.sin θ),
    -(√(2 * η / α) * (α / √(α * γ - β ^ 2)) * Real.sin θ))

/-- The parametrization of the ellipse is smooth. -/
theorem contDiff_point (α β γ η : ℝ) : ContDiff ℝ ∞ (point α β γ η) := by
  unfold point
  exact (contDiff_const.mul (Real.contDiff_cos.add (contDiff_const.mul Real.contDiff_sin))).prodMk
    (contDiff_const.mul Real.contDiff_sin).neg

/-- The parametrization of the ellipse has period `2 π`. -/
theorem periodic_point (α β γ η : ℝ) : Function.Periodic (point α β γ η) (2 * Real.pi) := by
  intro θ
  simp only [point, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- A definite quadratic form is bounded below by a multiple of the sum of squares: an identity
behind this bound. -/
theorem add_mul_quad (α β γ t u : ℝ) :
    (α + γ) * (α * t ^ 2 + 2 * β * t * u + γ * u ^ 2) =
      (α * γ - β ^ 2) * (t ^ 2 + u ^ 2) + (α * t + β * u) ^ 2 + (β * t + γ * u) ^ 2 := by
  ring

/-- The points of the parametrization lie on the level `2 η` of the quadratic form. -/
theorem quad_point (hD : 0 < α * γ - β ^ 2) (hη : 0 < η / α) (θ : ℝ) :
    α * (point α β γ η θ).1 ^ 2 + 2 * β * (point α β γ η θ).1 * (point α β γ η θ).2 +
      γ * (point α β γ η θ).2 ^ 2 = 2 * η := by
  have hα : α ≠ 0 := by
    rintro rfl
    simp at hη
  have h1 : √(2 * η / α) ^ 2 = 2 * η / α := Real.sq_sqrt (by
    have : 2 * η / α = 2 * (η / α) := by ring
    rw [this]
    positivity)
  have h2 : √(α * γ - β ^ 2) ^ 2 = α * γ - β ^ 2 := Real.sq_sqrt hD.le
  have h3 : √(α * γ - β ^ 2) ≠ 0 := (Real.sqrt_pos.2 hD).ne'
  have h4 := Real.cos_sq_add_sin_sq θ
  simp only [point]
  have e : α * (√(2 * η / α) * (Real.cos θ + β / √(α * γ - β ^ 2) * Real.sin θ)) ^ 2 +
      2 * β * (√(2 * η / α) * (Real.cos θ + β / √(α * γ - β ^ 2) * Real.sin θ)) *
        -(√(2 * η / α) * (α / √(α * γ - β ^ 2)) * Real.sin θ) +
      γ * (-(√(2 * η / α) * (α / √(α * γ - β ^ 2)) * Real.sin θ)) ^ 2 =
      α * √(2 * η / α) ^ 2 * (Real.cos θ ^ 2 +
        (α * γ - β ^ 2) / √(α * γ - β ^ 2) ^ 2 * Real.sin θ ^ 2) := by
    field_simp
    ring
  rw [e, h1, h2, div_self hD.ne', one_mul, h4]
  field_simp

/-- The parametrization is injective on the circle: two parameters with the same point differ
by a multiple of `2 π`. -/
theorem exists_int_of_point_eq (hD : 0 < α * γ - β ^ 2) (hη : 0 < η / α) {θ θ' : ℝ}
    (h : point α β γ η θ = point α β γ η θ') : ∃ k : ℤ, θ - θ' = k * (2 * Real.pi) := by
  have hα : α ≠ 0 := by
    rintro rfl
    simp at hη
  have ha : 0 < √(2 * η / α) := Real.sqrt_pos.2 (by
    have : 2 * η / α = 2 * (η / α) := by ring
    rw [this]
    positivity)
  have hκ : 0 < √(α * γ - β ^ 2) := Real.sqrt_pos.2 hD
  have h1 : (point α β γ η θ).2 = (point α β γ η θ').2 := by rw [h]
  have h2 : (point α β γ η θ).1 = (point α β γ η θ').1 := by rw [h]
  simp only [point, neg_inj] at h1 h2
  have hsin : Real.sin θ = Real.sin θ' :=
    mul_left_cancel₀ (mul_ne_zero ha.ne' (div_ne_zero hα hκ.ne')) h1
  have hcos : Real.cos θ = Real.cos θ' := by
    have h3 := mul_left_cancel₀ ha.ne' h2
    rw [hsin] at h3
    exact add_right_cancel h3
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  exact ⟨k, by rw [hk]; ring⟩

/-- Every point of the level `2 η` of the quadratic form is a point of the parametrization. -/
theorem exists_point_eq (hD : 0 < α * γ - β ^ 2) (hη : 0 < η / α) {t u : ℝ}
    (h : α * t ^ 2 + 2 * β * t * u + γ * u ^ 2 = 2 * η) : ∃ θ, (t, u) = point α β γ η θ := by
  have hα : α ≠ 0 := by
    rintro rfl
    simp at hη
  have hpos : 0 < 2 * η / α := by
    have : 2 * η / α = 2 * (η / α) := by ring
    rw [this]
    positivity
  have ha : 0 < √(2 * η / α) := Real.sqrt_pos.2 hpos
  have ha2 : √(2 * η / α) ^ 2 = 2 * η / α := Real.sq_sqrt hpos.le
  have hκ : 0 < √(α * γ - β ^ 2) := Real.sqrt_pos.2 hD
  have hκ2 : √(α * γ - β ^ 2) ^ 2 = α * γ - β ^ 2 := Real.sq_sqrt hD.le
  have hη0 : η ≠ 0 := by
    rintro rfl
    simp at hη
  have hunit : ((t + β / α * u) / √(2 * η / α)) ^ 2 +
      (-(√(α * γ - β ^ 2) * u / (α * √(2 * η / α)))) ^ 2 = 1 := by
    have e : ((t + β / α * u) / √(2 * η / α)) ^ 2 +
        (-(√(α * γ - β ^ 2) * u / (α * √(2 * η / α)))) ^ 2 =
        ((t + β / α * u) ^ 2 + √(α * γ - β ^ 2) ^ 2 * u ^ 2 / α ^ 2) / √(2 * η / α) ^ 2 := by
      field_simp
    rw [e, ha2, hκ2, div_eq_one_iff_eq hpos.ne']
    field_simp
    linear_combination α * h
  obtain ⟨θ, hc, hs⟩ := Knot.exists_cos_sin_of_sq_add_sq_eq_one hunit
  refine ⟨θ, ?_⟩
  simp only [point, hc, hs]
  ext
  · show t = _
    field_simp
    ring
  · show u = _
    field_simp

/-- The velocity of the parametrization is a positive constant multiple of the Hamiltonian
vector `(β t + γ u, -(α t + β u))` of half the quadratic form. -/
theorem hasDerivAt_point (hD : 0 < α * γ - β ^ 2) (θ : ℝ) :
    HasDerivAt (point α β γ η)
      ((1 / √(α * γ - β ^ 2)) •
        (β * (point α β γ η θ).1 + γ * (point α β γ η θ).2,
          -(α * (point α β γ η θ).1 + β * (point α β γ η θ).2))) θ := by
  have hκ : 0 < √(α * γ - β ^ 2) := Real.sqrt_pos.2 hD
  have hκ2 : √(α * γ - β ^ 2) ^ 2 = α * γ - β ^ 2 := Real.sq_sqrt hD.le
  have h1 : HasDerivAt (fun θ => √(2 * η / α) *
      (Real.cos θ + β / √(α * γ - β ^ 2) * Real.sin θ))
      (√(2 * η / α) * (-Real.sin θ + β / √(α * γ - β ^ 2) * Real.cos θ)) θ :=
    ((Real.hasDerivAt_cos θ).add ((Real.hasDerivAt_sin θ).const_mul _)).const_mul _
  have h2 : HasDerivAt (fun θ => -(√(2 * η / α) * (α / √(α * γ - β ^ 2)) * Real.sin θ))
      (-(√(2 * η / α) * (α / √(α * γ - β ^ 2)) * Real.cos θ)) θ :=
    ((Real.hasDerivAt_sin θ).const_mul _).neg
  have h3 := h1.prodMk h2
  have e : (1 / √(α * γ - β ^ 2)) •
      (β * (point α β γ η θ).1 + γ * (point α β γ η θ).2,
        -(α * (point α β γ η θ).1 + β * (point α β γ η θ).2)) =
      (√(2 * η / α) * (-Real.sin θ + β / √(α * γ - β ^ 2) * Real.cos θ),
        -(√(2 * η / α) * (α / √(α * γ - β ^ 2)) * Real.cos θ)) := by
    simp only [point, Prod.smul_mk, smul_eq_mul]
    ext
    · show 1 / √(α * γ - β ^ 2) *
          (β * (√(2 * η / α) * (Real.cos θ + β / √(α * γ - β ^ 2) * Real.sin θ)) +
            γ * -(√(2 * η / α) * (α / √(α * γ - β ^ 2)) * Real.sin θ)) =
        √(2 * η / α) * (-Real.sin θ + β / √(α * γ - β ^ 2) * Real.cos θ)
      field_simp
      linear_combination (√(2 * η / α) * Real.sin θ) * hκ2
    · show 1 / √(α * γ - β ^ 2) *
          -(α * (√(2 * η / α) * (Real.cos θ + β / √(α * γ - β ^ 2) * Real.sin θ)) +
            β * -(√(2 * η / α) * (α / √(α * γ - β ^ 2)) * Real.sin θ)) =
        -(√(2 * η / α) * (α / √(α * γ - β ^ 2)) * Real.cos θ)
      field_simp
      ring
  rw [e]
  exact h3

end PlaneConic
