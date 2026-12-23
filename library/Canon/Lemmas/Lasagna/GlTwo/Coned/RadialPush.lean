/-
Radial collapses of balls round the origin onto their spheres.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial collapses

With a profile of the radius that is `1` up to radius `1` and increases after, the punctured unit
ball of `ℝ⁴` collapses along its rays onto the sphere, and the outside is only pushed, not moved at
all from radius `1 + δ` on.  The width `δ` may depend on parameters.

## Main definitions and results

* `Lasagna.GlTwo.pushProfile`, `Lasagna.GlTwo.radialPush`: the profile and the collapse.
* `Lasagna.GlTwo.exists_fderiv_radialPush`: the differential is as large as the image allows.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The profile of the radius: `1` up to `1`, increasing after, the identity from `1 + δ` on. -/
def pushProfile (δ r : ℝ) : ℝ := 1 + (r - 1) * Real.smoothTransition ((r - 1) / δ)

theorem pushProfile_of_le_one {δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ 1) : pushProfile δ r = 1 := by
  simp [pushProfile, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hr) hδ.le)]

theorem pushProfile_of_le {δ r : ℝ} (hδ : 0 < δ) (hr : 1 + δ ≤ r) : pushProfile δ r = r := by
  simp [pushProfile,
    Real.smoothTransition.one_of_one_le (by rw [one_le_div hδ]; exact le_sub_iff_add_le'.2 hr : 1 ≤
        (r - 1) / δ)]

theorem one_le_pushProfile {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : 1 ≤ pushProfile δ r := by
  rcases le_or_gt r 1 with hr | hr
  · rw [pushProfile_of_le_one hδ hr]
  · simp only [pushProfile, le_add_iff_nonneg_right]
    exact mul_nonneg (sub_nonneg.2 hr.le) (Real.smoothTransition.nonneg _)

theorem pushProfile_le {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : pushProfile δ r ≤ max 1 r := by
  rcases le_or_gt r 1 with hr | hr
  · rw [pushProfile_of_le_one hδ hr]
    exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    simp only [pushProfile]
    nlinarith [Real.smoothTransition.le_one ((r - 1) / δ)]

theorem deriv_pushProfile_pos {δ r : ℝ} (hδ : 0 < δ) (hr : 1 < r) :
    0 < deriv (pushProfile δ) r := by
  have hs := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) ((r - 1) / δ)
  have hd : HasDerivAt (pushProfile δ)
      (Real.smoothTransition ((r - 1) / δ) +
        (r - 1) * (deriv Real.smoothTransition ((r - 1) / δ) * (1 / δ))) r := by
    have h := (((hasDerivAt_id' r).sub_const 1).mul
      (hs.hasDerivAt.comp r (((hasDerivAt_id' r).sub_const 1).div_const δ))).const_add 1
    exact h.congr_deriv (by simp)
  rw [hd.deriv]
  exact add_pos_of_pos_of_nonneg
    (Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 hr) hδ))
    (mul_nonneg (sub_nonneg.2 hr.le) (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
      (by positivity)))

/-- The derivative of the norm. -/
theorem hasFDerivAt_norm_of_ne {q : E4} (hq : q ≠ 0) :
    HasFDerivAt (fun x : E4 => ‖x‖) (‖q‖⁻¹ • innerSL ℝ q) q := by
  have h := (hasStrictFDerivAt_norm_sq q).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hq))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- **The differential of a radial map**, given by the profile `g` of the radius, reaches every
vector, only those orthogonal to the ray where the profile stands still. -/
theorem exists_fderiv_radial {g : ℝ → ℝ} {y u : E4} (hy : y ≠ 0)
    (hg : DifferentiableAt ℝ g ‖y‖) (hpos : 0 < g ‖y‖) (hu : deriv g ‖y‖ = 0 → ⟪y, u⟫ = 0) :
    ∃ v, fderiv ℝ (fun x : E4 => (g ‖x‖ * ‖x‖⁻¹) • x) y v = u := by
  set r := ‖y‖
  have hr : 0 < r := norm_pos_iff.2 hy
  set m := g r
  set c := deriv g r
  have hn := hasFDerivAt_norm_of_ne hy
  have hd := ((hg.hasDerivAt.mul (hasDerivAt_inv hr.ne')).comp_hasFDerivAt y hn).smul
    (hasFDerivAt_id y)
  rw [show fderiv ℝ (fun x : E4 => (g ‖x‖ * ‖x‖⁻¹) • x) y = _ from hd.fderiv]
  have hyy : ⟪y, y⟫ = r ^ 2 := real_inner_self_eq_norm_sq y
  set a := ⟪y, u⟫ / r ^ 2
  have hca : a / c * c = a := by
    rcases eq_or_ne c 0 with h | h
    · simp [a, hu h]
    · exact div_mul_cancel₀ _ h
  refine ⟨(r / m) • (u - a • y) + (a / c) • y, ?_⟩
  have h1 : ⟪y, u - a • y⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hyy, div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne'),
      sub_self]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, inner_add_right, real_inner_smul_right, h1, hyy, smul_eq_mul,
    mul_zero, zero_add, id_eq, comp_apply, Pi.mul_apply]
  have e1 : m * r⁻¹ * (r / m) = 1 := by field_simp
  have e2 : ∀ X : ℝ,
      (c * r⁻¹ + m * -(r ^ 2)⁻¹) * (r⁻¹ * (X * r ^ 2)) + m * r⁻¹ * X = X * c := fun X => by
    field_simp
    ring
  calc (m * r⁻¹) • ((r / m) • (u - a • y) + (a / c) • y) +
        ((c * r⁻¹ + m * -(r ^ 2)⁻¹) * (r⁻¹ * (a / c * r ^ 2))) • y
      = (m * r⁻¹ * (r / m)) • (u - a • y) +
          ((c * r⁻¹ + m * -(r ^ 2)⁻¹) * (r⁻¹ * (a / c * r ^ 2)) + m * r⁻¹ * (a / c)) • y := by
        module
    _ = u := by
        rw [e1, e2, hca, one_smul, sub_add_cancel]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The collapse with a width depending on a parameter. -/
def radialPush (w : P → ℝ) (x : P × E4) : E4 :=
  (pushProfile (w x.1) ‖x.2‖ * ‖x.2‖⁻¹) • x.2

variable {w : P → ℝ} {p : P} {y : E4}

theorem contDiffAt_radialPush (hw : ContDiff ℝ ∞ w) (hpos : 0 < w p) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (radialPush w) (p, y) := by
  have hn : ContDiffAt ℝ ∞ (fun x : P × E4 => ‖x.2‖) (p, y) := contDiffAt_snd.norm ℝ hy
  have h1 : ContDiffAt ℝ ∞ (fun x : P × E4 => pushProfile (w x.1) ‖x.2‖) (p, y) :=
    contDiffAt_const.add ((hn.sub contDiffAt_const).mul (Real.smoothTransition.contDiffAt.comp (p, y)
      ((hn.sub contDiffAt_const).div (hw.contDiffAt.comp (p, y) contDiffAt_fst) hpos.ne')))
  exact (h1.mul (hn.inv (norm_ne_zero_iff.2 hy))).smul contDiffAt_snd

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem norm_radialPush (hpos : 0 < w p) (hy : y ≠ 0) :
    ‖radialPush w (p, y)‖ = pushProfile (w p) ‖y‖ := by
  rw [radialPush, norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hy), mul_one,
    Real.norm_of_nonneg (zero_le_one.trans (one_le_pushProfile hpos _))]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- In the unit ball the collapse takes the direction. -/
theorem radialPush_of_le (hpos : 0 < w p) (hy : ‖y‖ ≤ 1) :
    radialPush w (p, y) = ‖y‖⁻¹ • y := by
  rw [radialPush, pushProfile_of_le_one hpos hy, one_mul]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Far out it is the identity. -/
theorem radialPush_of_ge (hpos : 0 < w p) (hy : 1 + w p ≤ ‖y‖) : radialPush w (p, y) = y := by
  rw [radialPush, pushProfile_of_le hpos hy, mul_inv_cancel₀ (by linarith), one_smul]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- **The differential reaches every vector tangent to the sphere, and every vector outside the
unit ball.** -/
theorem exists_fderiv_radialPush (hpos : 0 < w p) (hy : y ≠ 0) {u : E4}
    (hu : ‖y‖ ≤ 1 → ⟪y, u⟫ = 0) :
    ∃ v, fderiv ℝ (fun x => radialPush w (p, x)) y v = u := by
  have hdiff : DifferentiableAt ℝ (pushProfile (w p)) ‖y‖ := by
    unfold pushProfile
    exact (differentiableAt_const _).add ((differentiableAt_id.sub (differentiableAt_const _)).mul
      (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).comp ‖y‖
        ((differentiableAt_id.sub (differentiableAt_const _)).div_const _)))
  exact exists_fderiv_radial hy hdiff (zero_lt_one.trans_le (one_le_pushProfile hpos _)) fun h =>
    hu (not_lt.1 fun hlt => (deriv_pushProfile_pos hpos hlt).ne' h)

end Lasagna.GlTwo

end
