/-
An inversion of four-space which respects the second coordinate near the first plane.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# An inversion of the product of two planes

On the product of two planes there is a smooth positive function, homogeneous of degree two, which
is the square of the length of the first coordinate near the first plane.  Division by it, after a
reflection, is an involution that preserves the orientation, exchanges the origin with infinity and
carries planes parallel to the first one, near it, to graphs over it.

## Main definitions

* `HandleCalculus.Gompf.gauge`: the homogeneous function.
* `HandleCalculus.Gompf.invert`: the inversion.

## Main results

* `HandleCalculus.Gompf.invert_invert`: it is an involution.
* `HandleCalculus.Gompf.det_fderiv_invert_pos`: it preserves the orientation.
-/

open Set Function Filter Topology Metric Complex
open scoped ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- A smooth function of degree two on the product of two planes which near the first plane is the
square of the length of the first coordinate. -/
def gauge (p : ℂ × ℂ) : ℝ :=
  ‖p.1‖ ^ 2 + Real.smoothTransition (4 * (‖p.2‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) - 1) * ‖p.2‖ ^ 2

variable {p : ℂ × ℂ}

theorem norm_sq_add_pos (hp : p ≠ 0) : 0 < ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rcases eq_or_ne p.1 0 with h | h
  · have h2 : p.2 ≠ 0 := fun h2 => hp (Prod.ext h h2)
    positivity
  · positivity

theorem gauge_eq_of_le (h : 3 * ‖p.2‖ ^ 2 ≤ ‖p.1‖ ^ 2) : gauge p = ‖p.1‖ ^ 2 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [gauge]
  · have h1 := norm_sq_add_pos hp
    rw [gauge, Real.smoothTransition.zero_of_nonpos, zero_mul, add_zero]
    rw [sub_nonpos, ← mul_div_assoc, div_le_one h1]
    linarith

theorem gauge_le (p : ℂ × ℂ) : gauge p ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [gauge]
  gcongr
  exact mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)

theorem norm_sq_le_gauge (p : ℂ × ℂ) : ‖p‖ ^ 2 ≤ gauge p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [gauge]
  have h1 := norm_sq_add_pos hp
  have h2 := Real.smoothTransition.nonneg (4 * (‖p.2‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) - 1)
  rw [Prod.norm_def]
  rcases le_total ‖p.2‖ ‖p.1‖ with h | h
  · rw [max_eq_left h, gauge]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right h, gauge, Real.smoothTransition.one_of_one_le, one_mul]
    · exact le_add_of_nonneg_left (by positivity)
    · have h3 : ‖p.1‖ ^ 2 ≤ ‖p.2‖ ^ 2 := by gcongr
      rw [le_sub_iff_add_le, ← mul_div_assoc, le_div_iff₀ h1]
      linarith

theorem gauge_pos (hp : p ≠ 0) : 0 < gauge p :=
  (by positivity : 0 < ‖p‖ ^ 2).trans_le (norm_sq_le_gauge p)

theorem gauge_smul (c : ℝ) (p : ℂ × ℂ) : gauge (c • p) = c ^ 2 * gauge p := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [gauge]
  · have h : ‖(c • p).2‖ ^ 2 / (‖(c • p).1‖ ^ 2 + ‖(c • p).2‖ ^ 2) =
        ‖p.2‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
      simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, ← mul_add]
      exact mul_div_mul_left _ _ (by positivity)
    rw [gauge, h, gauge]
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring

theorem contDiffAt_gauge (hp : p ≠ 0) : ContDiffAt ℝ ∞ gauge p := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ => ‖q.1‖ ^ 2 := contDiff_fst.norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun q : ℂ × ℂ => ‖q.2‖ ^ 2 := contDiff_snd.norm_sq ℝ
  exact h1.contDiffAt.add ((Real.smoothTransition.contDiffAt.comp p
    ((contDiffAt_const.mul (h2.contDiffAt.div (h1.add h2).contDiffAt
      (norm_sq_add_pos hp).ne')).sub contDiffAt_const)).mul h2.contDiffAt)

/-- The reflection in the first plane. -/
def reflect : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
  conjCLE.prodCongr (.refl ℝ ℂ)

theorem gauge_reflect (p : ℂ × ℂ) : gauge (reflect p) = gauge p := by
  simp [gauge, reflect]

/-- The inversion. -/
def invert (p : ℂ × ℂ) : ℂ × ℂ :=
  (gauge p)⁻¹ • reflect p

theorem gauge_invert (p : ℂ × ℂ) : gauge (invert p) = (gauge p)⁻¹ := by
  rw [invert, gauge_smul, gauge_reflect]
  rcases eq_or_ne (gauge p) 0 with h | h
  · simp [h]
  · field_simp

theorem invert_ne_zero (hp : p ≠ 0) : invert p ≠ 0 := by
  rw [invert, smul_ne_zero_iff]
  exact ⟨inv_ne_zero (gauge_pos hp).ne', by simpa using hp⟩

/-- The inversion is an involution. -/
theorem invert_invert (p : ℂ × ℂ) : invert (invert p) = p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [invert]
  · have h := (gauge_pos hp).ne'
    have h1 : reflect (reflect p) = p := by simp [reflect]
    rw [invert, gauge_invert, inv_inv, invert, map_smul, smul_smul, mul_inv_cancel₀ h, one_smul, h1]

theorem contDiffAt_invert (hp : p ≠ 0) : ContDiffAt ℝ ∞ invert p :=
  ((contDiffAt_gauge hp).inv (gauge_pos hp).ne').smul reflect.contDiff.contDiffAt

/-- The inversion preserves the orientation. -/
theorem det_fderiv_invert_pos (hp : p ≠ 0) : 0 < (fderiv ℝ invert p).det := by
  have hg := gauge_pos hp
  have h1 := ((contDiffAt_gauge hp).differentiableAt (by simp)).hasFDerivAt
  -- the function is homogeneous of degree two
  have hE : fderiv ℝ gauge p p = 2 * gauge p := by
    have h2 : HasDerivAt (fun t : ℝ => gauge (t • p)) (fderiv ℝ gauge p p) 1 := by
      have h3 : HasDerivAt (fun t : ℝ => t • p) p 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
      exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • p) 1 (by simpa using h1) h3
    have h4 : HasDerivAt (fun t : ℝ => gauge (t • p)) (2 * gauge p) 1 := by
      simp only [gauge_smul]
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (gauge p)
    exact h2.unique h4
  have h5 : HasFDerivAt invert _ p :=
    ((hasDerivAt_inv hg.ne').comp_hasFDerivAt p h1).smul reflect.hasFDerivAt
  let T : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ :=
    LinearMap.transvection (-(gauge p)⁻¹ • (fderiv ℝ gauge p : ℂ × ℂ →ₗ[ℝ] ℝ)) p
  have h6 : (fderiv ℝ invert p : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) =
      (gauge p)⁻¹ • ((reflect : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) ∘ₗ T := by
    rw [h5.fderiv]
    refine LinearMap.ext fun v => ?_
    simp [T, LinearMap.transvection.apply, smul_smul, pow_two, mul_assoc]
  have h7 : LinearMap.det ((reflect : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = -1 := by
    have h8 : (((reflect : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)) =
        LinearMap.prodMap conjAe.toLinearEquiv.toLinearMap LinearMap.id := rfl
    rw [h8, LinearMap.det_prodMap, det_conjAe, LinearMap.det_id, mul_one]
  have h9 : LinearMap.det T = -1 := by
    rw [LinearMap.transvection.det]
    simp [hE]
    field_simp
    norm_num
  rw [ContinuousLinearMap.det, h6, LinearMap.det_smul, LinearMap.det_comp, h7, h9]
  have h10 : Module.finrank ℝ (ℂ × ℂ) = 4 := by simp [finrank_real_complex]
  rw [h10]
  norm_num
  positivity

end HandleCalculus.Gompf
