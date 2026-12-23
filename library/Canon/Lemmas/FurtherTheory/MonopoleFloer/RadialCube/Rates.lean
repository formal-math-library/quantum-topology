/-
The scalar equations along an irreducible trajectory on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Frames

/-!
# Scalar equations with a slow coefficient

An irreducible trajectory of constant data moves slowly from a small radius zero to a positive one.
Its linearised equation consists of scalar equations with the coefficients below.

## Main definitions

* `RadialCube.radius`: the radius of the trajectory.
* `RadialCube.growth`: the solution of a Riccati equation with the square of the radius.

## Main results

* `RadialCube.hasDerivAt_radius`: the radius moves by the flow.
* `RadialCube.hasDerivAt_deriv_radius`: its velocity solves the linearised equation.
* `RadialCube.isSolved_growth`: the equations that the Riccati equation splits off.
-/

open scoped ContDiff Topology
open MonopoleFloer Set Filter Manifold.FlatTorus

noncomputable section

namespace FurtherTheory

namespace TorusCube

/-- A coefficient in slower or faster time. -/
theorem HasRatesAt.comp_mul {c h : ℝ → ℝ} {a b θ : ℝ} (hr : HasRatesAt c h a b) (hθ : 0 < θ) :
    HasRatesAt (fun t => θ * c (θ * t)) (fun t => h (θ * t)) (θ * a) (θ * b) where
  contDiff := hr.contDiff.comp (contDiff_const.mul contDiff_id)
  pos t := hr.pos _
  hasDerivAt t := ((hr.hasDerivAt (θ * t)).comp t ((hasDerivAt_id t).const_mul θ)).congr_deriv (by
    ring)
  late := by
    obtain ⟨K, hK⟩ := hr.late
    refine ⟨K, fun t ht => ?_⟩
    have h1 := hK (θ * t) (by positivity)
    rwa [show -b * (θ * t) = -(θ * b) * t by ring] at h1
  early := by
    obtain ⟨K, hK⟩ := hr.early
    refine ⟨K, fun t ht => ?_⟩
    have h1 := hK (θ * t) (by positivity)
    rwa [show a * (θ * t) = θ * a * t by ring, ← mul_neg] at h1

end TorusCube

open TorusCube

namespace RadialCube

/-- The number `β` of the flow whose irreducible trajectories have the speed `θ`. -/
def offset (θ : ℝ) : ℝ := 1 - 2 * θ

/-- The factor of the radial term of that flow. -/
def coupling (θ : ℝ) : ℝ := (4 * (1 + 2 * θ))⁻¹

/-- The radius along an irreducible trajectory. -/
def radius (θ t : ℝ) : ℝ := √(8 * θ * (1 + 2 * θ)) * flowUnstable (θ * t)

/-- A solution of a Riccati equation with the square of the radius. -/
def growth (θ t : ℝ) : ℝ := 1 + 2 * θ + 2 * θ * crossForm (θ * t)

variable {θ : ℝ} (hθ : 0 < θ)

/-- The radius is smooth. -/
theorem contDiff_radius : ContDiff ℝ ∞ (radius θ) :=
  contDiff_const.mul (contDiff_flowUnstable.comp (contDiff_const.mul contDiff_id))

include hθ

/-- The square of the radius. -/
theorem radius_sq (t : ℝ) :
    radius θ t ^ 2 = 4 * θ * (1 + 2 * θ) * (1 + crossForm (θ * t)) := by
  rw [radius, mul_pow, Real.sq_sqrt (by positivity), crossForm]
  linear_combination 4 * θ * (1 + 2 * θ) * flowUnstable_sq_add (θ * t)

/-- The radius is positive. -/
theorem radius_pos (t : ℝ) : 0 < radius θ t :=
  mul_pos (Real.sqrt_pos.2 (by positivity)) (flowUnstable_pos _)

/-- The radial term along the trajectory. -/
theorem coupling_mul_radius_sq (t : ℝ) :
    coupling θ * radius θ t ^ 2 = θ * (1 + crossForm (θ * t)) := by
  rw [radius_sq hθ, coupling]
  field_simp

/-- **The radius moves by the flow.** -/
theorem hasDerivAt_radius (t : ℝ) : HasDerivAt (radius θ)
    (-((-1 + offset θ + coupling θ * radius θ t ^ 2) * radius θ t)) t := by
  refine (((hasDerivAt_flowUnstable (θ * t)).comp t ((hasDerivAt_id t).const_mul θ)).const_mul
    _).congr_deriv ?_
  rw [coupling_mul_radius_sq hθ, offset, radius, crossForm]
  linear_combination θ * √(8 * θ * (1 + 2 * θ)) * flowUnstable (θ * t) *
    flowUnstable_sq_add (θ * t)

/-- The coefficient of the radial part of a variation along the trajectory. -/
theorem coefficient_eq (t : ℝ) : -1 + (offset θ + 3 * coupling θ * radius θ t ^ 2) =
    θ * (1 + 2 * (3 / 2) * crossForm (θ * t)) := by
  rw [mul_assoc, coupling_mul_radius_sq hθ, offset]
  ring

/-- The coefficient grows from negative to positive. -/
theorem hasRatesAt_coefficient : ∃ h, HasRatesAt
    (fun t => -1 + (offset θ + 3 * coupling θ * radius θ t ^ 2)) h (-(2 * θ)) (4 * θ) := by
  have h1 := (hasRatesAt_crossForm 1 (3 / 2)).comp_mul hθ
  rw [show θ * (1 - 2 * (3 / 2)) = -(2 * θ) by ring, show θ * (1 + 2 * (3 / 2)) = 4 * θ by ring]
    at h1
  exact ⟨_, by simpa only [coefficient_eq hθ] using h1⟩

/-- **The velocity of the radius** solves the linearised equation. -/
theorem hasDerivAt_deriv_radius (t : ℝ) : HasDerivAt (deriv (radius θ))
    (-((-1 + (offset θ + 3 * coupling θ * radius θ t ^ 2)) * deriv (radius θ) t)) t := by
  have h1 : deriv (radius θ) = fun t => θ * (1 - crossForm (θ * t)) * radius θ t :=
    funext fun t => by
      rw [(hasDerivAt_radius hθ t).deriv, coupling_mul_radius_sq hθ, offset]
      ring
  have h2 : HasDerivAt (fun t => crossForm (θ * t)) _ t :=
    (hasDerivAt_crossForm (θ * t)).comp t ((hasDerivAt_id t).const_mul θ)
  rw [h1]
  refine (((h2.const_sub 1).const_mul θ).fun_mul (hasDerivAt_radius hθ t)).congr_deriv ?_
  rw [coefficient_eq hθ, coupling_mul_radius_sq hθ, offset]
  ring

/-- The radius grows. -/
theorem deriv_radius_pos (t : ℝ) : 0 < deriv (radius θ) t := by
  have h1 := flowUnstable_sq_add (θ * t)
  have h2 := flowStable_pos (θ * t)
  have h3 := radius_pos hθ t
  rw [(hasDerivAt_radius hθ t).deriv, coupling_mul_radius_sq hθ, offset, crossForm, show
    -((-1 + (1 - 2 * θ) + θ * (1 + (flowUnstable (θ * t) ^ 2 - flowStable (θ * t) ^ 2))) *
      radius θ t) = 2 * θ * flowStable (θ * t) ^ 2 * radius θ t by
    linear_combination -(θ * radius θ t) * h1]
  positivity

/-- The velocity is slow. -/
theorem isSlow_deriv_radius : IsSlow (deriv (radius θ)) := by
  obtain ⟨h, hr⟩ := hasRatesAt_coefficient hθ
  have h1 := exists_eq_smul_of_hasDerivAt (f' := fun t =>
    -(-1 + (offset θ + 3 * coupling θ * radius θ t ^ 2))) (fun t => (hr.pos t).ne')
    (fun t => (hr.hasDerivAt t).congr_deriv (neg_mul _ _).symm)
    (fun t => (hasDerivAt_deriv_radius hθ t).congr_deriv (neg_mul _ _).symm)
  have h2 := hr.isSlow_self (by linarith) (by linarith)
  refine h2.of_le (contDiff_infty_iff_deriv.1 contDiff_radius).2 ‖(h 0)⁻¹ • deriv (radius θ) 0‖
    fun t => ?_
  rw [h1 t, norm_smul, mul_comm]

/-- **The Riccati equation.** -/
theorem hasDerivAt_growth (t : ℝ) :
    HasDerivAt (growth θ) (1 + radius θ t ^ 2 - growth θ t ^ 2) t := by
  have h2 : HasDerivAt (fun t => crossForm (θ * t)) _ t :=
    (hasDerivAt_crossForm (θ * t)).comp t ((hasDerivAt_id t).const_mul θ)
  refine ((h2.const_mul (2 * θ)).const_add (1 + 2 * θ)).congr_deriv ?_
  rw [radius_sq hθ, growth]
  ring

omit hθ in
/-- The solution is smooth. -/
theorem contDiff_growth : ContDiff ℝ ∞ (growth θ) :=
  contDiff_const.add (contDiff_const.mul (contDiff_crossForm.comp (contDiff_const.mul contDiff_id)))

omit hθ in
/-- The function `tanh 2t` is bounded. -/
theorem abs_crossForm_le (t : ℝ) : |crossForm t| ≤ 1 := by
  have h1 := flowUnstable_sq_add t
  rw [crossForm, abs_le]
  constructor <;> nlinarith [sq_nonneg (flowUnstable t), sq_nonneg (flowStable t)]

/-- The solution is bounded. -/
theorem abs_growth_le (t : ℝ) : |growth θ t| ≤ 1 + 4 * θ := by
  have h1 := abs_le.1 (abs_crossForm_le (θ * t))
  rw [growth, abs_le]
  constructor <;> nlinarith

/-- The solution and its negative have limits of one sign. -/
theorem isSolved_growth : IsSolved (growth θ) (![] : Fin 0 → ℝ → ℝ) False ∧
    IsSolved (fun t => -growth θ t) (![] : Fin 0 → ℝ → ℝ) False := by
  have h (ε : ℝ) (hε : ε ^ 2 = 1) :
      IsSolved (fun t => ε * growth θ t) (![] : Fin 0 → ℝ → ℝ) False := by
    have h1 := (hasRatesAt_crossForm (ε * (1 + 2 * θ) / θ) ε).comp_mul hθ
    have h2 := h1.isSolved (E := False) (by
      rw [show θ * (ε * (1 + 2 * θ) / θ - 2 * ε) * (θ * (ε * (1 + 2 * θ) / θ + 2 * ε)) =
        ε ^ 2 * (1 + 4 * θ) by field_simp; ring, hε]
      positivity) id
    convert h2 using 2 with t
    rw [growth]
    field_simp
  exact ⟨by simpa using h 1 (one_pow 2), by simpa using h (-1) (by norm_num)⟩

end RadialCube

end FurtherTheory
