/-
A tangent field without zeros of the model curve and its turns along the level curves.
-/
import Canon.Lemmas.Knot.RectSurface.Model.Param
import Canon.Lemmas.Topology.PoleDegree

/-!
# The turning of the level curves of the model

The curve `w ^ 2 = poly g a x` has the holomorphic tangent field `(2 w, poly' x)` without zeros.
Along a level curve the velocity is `levelFactor g a u θ` times this field, and this factor turns
`1 - 2 g` times in a period.

This file contains lemmas and auxiliary definitions only.
-/

open Set Complex
open scoped Real ContDiff

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ}

/-- A tangent field of the curve without zeros. -/
def tangentField (g : ℕ) (a : ℕ → ℝ) (q : ℂ × ℂ) : ℂ × ℂ := (2 * q.2, deriv (poly g a) q.1)

theorem tangentField_ne_zero (hr : IsRoots g a) {q : ℂ × ℂ} (hq : q ∈ curve g a) :
    tangentField g a q ≠ 0 := fun h => by
  have h1 : 2 * q.2 = 0 := congrArg Prod.fst h
  have h2 : deriv (poly g a) q.1 = 0 := congrArg Prod.snd h
  have h3 : q.2 = 0 := by simpa using h1
  exact deriv_poly_ne_zero hr (x := q.1) (by rw [← mem_curve.1 hq, h3, mul_zero]) h2

theorem fderiv_equation_smul_tangentField (g : ℕ) (a : ℕ → ℝ) (q : ℂ × ℂ) (c : ℂ) :
    fderiv ℝ (equation g a) q (c • tangentField g a q) = 0 := by
  rw [fderiv_real_equation]
  simp only [tangentField, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The velocity of a level curve in the tangent field. -/
def levelFactor (g : ℕ) (a : ℕ → ℝ) (u θ : ℝ) : ℂ :=
  I * sinh ((u : ℂ) + 2 * θ * I) / collarW g a ((u : ℂ) + 2 * θ * I)

theorem deriv_level_eq_smul (hr : IsRoots g a) {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    deriv (level g a u) θ = levelFactor g a u θ • tangentField g a (level g a u θ) := by
  set z : ℂ := (u : ℂ) + 2 * θ * I with hz
  have hd : HasDerivAt (level g a u) (deriv (level g a u) θ) θ :=
    ((contDiff_level hu).differentiable (by simp) θ).hasDerivAt
  have h1 : (deriv (level g a u) θ).1 = sinh z * (2 * I) :=
    (HasFDerivAt.comp_hasDerivAt θ hasFDerivAt_fst hd).unique
      (hasDerivAt_fst_level g a u θ)
  have h2 : fderiv ℝ (equation g a) (level g a u θ) (deriv (level g a u) θ) = 0 := by
    have h := (((contDiff_equation g a).differentiable (by simp)) (level g a u θ)).hasFDerivAt
      |>.comp_hasDerivAt θ hd
    refine h.unique ((hasDerivAt_const θ (0 : ℂ)).congr_of_eventuallyEq ?_)
    exact Filter.Eventually.of_forall fun t => level_mem_curve hr hu t
  rw [fderiv_real_equation] at h2
  have hy : (level g a u θ).2 = collarW g a z := rfl
  have hW : collarW g a z ≠ 0 := collarW_ne_zero
  refine Prod.ext ?_ ?_
  · rw [h1, Prod.smul_fst, smul_eq_mul, tangentField, hy, levelFactor, ← hz]
    field_simp
  · rw [hy] at h2
    rw [Prod.smul_snd, smul_eq_mul, tangentField, levelFactor, ← hz,
      div_mul_eq_mul_div, eq_div_iff hW]
    rw [h1] at h2
    linear_combination h2 / 2

/-- **The turning number.**  The velocity of a level curve turns `1 - 2 g` times against the
tangent field. -/
theorem winds_levelFactor {u : ℝ} (hu : 0 < u) :
    PoleDegree.Winds (levelFactor g a u) (1 - 2 * g) := by
  let z : ℝ → ℂ := fun θ => (u : ℂ) + 2 * θ * I
  have hz : ∀ θ, 0 < (z θ).re := fun θ => by simp only [z, re_level_arg]; exact hu
  have hcz : Continuous z := by fun_prop
  let A : ℕ → ℝ → ℂ := fun j θ => log (1 - exp (-(z θ - Real.arccos (a j) * I)))
  let B : ℕ → ℝ → ℂ := fun j θ => log (1 - exp (-(z θ + Real.arccos (a j) * I)))
  let E : ℝ → ℂ := fun θ => log (1 - exp (-(2 * z θ)))
  have hre : ∀ θ, 0 < (1 - exp (-(2 * z θ))).re := fun θ => by
    have h := (re_one_sub_exp_pos (z := 2 * z θ) (by simpa using hz θ) 0).1
    simpa using h
  let c₀ : ℂ := log (((Real.sqrt (2 ^ (2 * g + 1)) : ℝ) : ℂ))
  -- the periodic part
  let P : ℝ → ℂ := fun θ => E θ - ∑ j ∈ Finset.range (2 * g + 1), (A j θ / 2 + B j θ / 2)
  have hP : Continuous P := by
    refine (Continuous.clog (by fun_prop) fun θ => mem_slitPlane_of_re_pos (hre θ)).sub
      (continuous_finsetSum _ fun j _ => ?_)
    refine ((Continuous.clog (by fun_prop) fun θ => mem_slitPlane_of_re_pos
      (re_one_sub_exp_pos (hz θ) _).1).div_const 2).add
      ((Continuous.clog (by fun_prop) fun θ => mem_slitPlane_of_re_pos
      (re_one_sub_exp_pos (hz θ) _).2).div_const 2)
  have hperiod : P (2 * π) = P 0 := by
    have he : ∀ b : ℂ, exp (-(z (2 * π) + b)) = exp (-(z 0 + b)) := fun b => by
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨-2, by simp only [z]; push_cast; ring⟩
    have he2 : exp (-(2 * z (2 * π))) = exp (-(2 * z 0)) := by
      rw [exp_eq_exp_iff_exists_int]
      exact ⟨-4, by simp only [z]; push_cast; ring⟩
    simp only [P, A, B, E, sub_eq_add_neg (z _), he, he2]
  refine ⟨fun θ => log I + (z θ - log 2 + c₀ - (2 * g + 1) * z θ / 2) + P θ,
    by fun_prop, fun θ => ?_, ?_⟩
  · have hc : exp c₀ = ((Real.sqrt (2 ^ (2 * g + 1)) : ℝ) : ℂ) :=
      exp_log (ofReal_ne_zero.2 (by positivity))
    have hE : exp (E θ) = 1 - exp (-(2 * z θ)) :=
      exp_log (slitPlane_ne_zero (mem_slitPlane_of_re_pos (hre θ)))
    have hsinh : sinh (z θ) = exp (z θ) * (1 - exp (-(2 * z θ))) / 2 := by
      rw [sinh, mul_sub, mul_one, ← exp_add]
      ring_nf
    have hW : collarW g a (z θ) = (exp c₀)⁻¹ * exp ((2 * g + 1) * z θ / 2) *
        exp (∑ j ∈ Finset.range (2 * g + 1), (A j θ / 2 + B j θ / 2)) := by
      rw [exp_sum, hc, collarW]
      simp only [exp_add]
      rfl
    show _ = I * sinh (z θ) / collarW g a (z θ)
    rw [hsinh, hW, ← hE]
    simp only [P, exp_add, exp_sub, exp_log I_ne_zero, exp_log (two_ne_zero (α := ℂ))]
    field_simp
  · simp only [hperiod, z]
    push_cast
    ring

end Knot.SpineModel

end
