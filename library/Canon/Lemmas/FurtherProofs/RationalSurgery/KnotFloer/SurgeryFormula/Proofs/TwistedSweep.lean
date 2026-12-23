/-
The coordinate along the longitude of the band that sweeps from one window to the next.
-/
import Canon.Lemmas.Analysis.SmoothReparametrisation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The sweep along the longitude

A band about the segment between two neighbouring windows keeps inside one window except on a
short interval of its first variable, where it is pushed on to the next window.  Its coordinate
along the longitude decreases in the second variable and stays within one turn, so that the band
can be embedded; over the short interval it is one line that passes both windows.

## Main definitions

* `KnotFloer.SurgeryFormula.sweepSquash`: the height inside the first window.
* `KnotFloer.SurgeryFormula.sweepPush`: the push on to the next window.
* `KnotFloer.SurgeryFormula.sweepBump`: where the band is pushed.
* `KnotFloer.SurgeryFormula.sweepAngle`, `sweepLine`: the coordinate and the line.

## Main results

* `KnotFloer.SurgeryFormula.sweepAngle_mem`: it stays within one turn.
* `KnotFloer.SurgeryFormula.sweepLine_spec`: the line.
-/

open Set Function Real
open scoped Real ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

/-- The height inside the first window: increasing, zero at zero and short of the sides. -/
def sweepSquash (τ : ℝ) : ℝ :=
  3 / (4 * π) * (arctan (16 * τ + 1) - π / 4)

/-- The push on to the next window at the lower heights. -/
def sweepPush (δ₀ τ : ℝ) : ℝ :=
  (2 * π - 3 / 4 * δ₀) * smoothTransition (-(2 * τ) - 1)

/-- One on the interval from `c` to `0` and zero outside its `e`-neighbourhood, up to periods. -/
def sweepBump (c e u : ℝ) : ℝ :=
  smoothStep (cos (-c / 2 + e)) (cos (c / 2)) (cos (u - c / 2))

/-- The coordinate along the longitude. -/
def sweepAngle (δ₀ x₁ c e : ℝ) (p : ℝ × ℝ) : ℝ :=
  x₁ - δ₀ * sweepSquash p.2 + sweepBump c e p.1 * sweepPush δ₀ p.2

/-- The coordinate on the interval where the band is pushed. -/
def sweepLine (δ₀ x₁ τ : ℝ) : ℝ :=
  x₁ - δ₀ * sweepSquash τ + sweepPush δ₀ τ

/-- The squash is increasing and between `-9 / 16` and `3 / 16`, zero at zero and beyond `-1 / 2`
in the lower half. -/
theorem sweepSquash_spec : ContDiff ℝ ∞ sweepSquash ∧
    (∀ τ, ∃ d > 0, HasDerivAt sweepSquash d τ) ∧
    (∀ τ, sweepSquash τ ∈ Ioo (-(9 / 16) : ℝ) (3 / 16)) ∧ sweepSquash 0 = 0 ∧
    ∀ τ ≤ -(1 / 2), sweepSquash τ ≤ -(1 / 2) := by
  have hπ := pi_pos
  refine ⟨?_, fun τ => ?_, fun τ => ?_, ?_, fun τ hτ => ?_⟩
  · exact contDiff_const.mul
      ((contDiff_arctan.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).sub
        contDiff_const)
  · refine ⟨3 / (4 * π) * (1 / (1 + (16 * τ + 1) ^ 2) * 16), by positivity, ?_⟩
    have h : HasDerivAt (fun τ : ℝ => 16 * τ + 1) 16 τ := by
      simpa using ((hasDerivAt_id τ).const_mul (16 : ℝ)).add_const 1
    exact ((h.arctan).sub_const (π / 4)).const_mul _
  · obtain ⟨h1, h2⟩ := arctan_mem_Ioo (16 * τ + 1)
    have e : sweepSquash τ * (4 * π) = 3 * (arctan (16 * τ + 1) - π / 4) := by
      rw [sweepSquash]
      field_simp
    constructor <;> nlinarith
  · rw [sweepSquash, mul_zero, zero_add, arctan_one, sub_self, mul_zero]
  · have h1 : arctan (16 * τ + 1) ≤ arctan (-7) := arctan_le_arctan_iff.2 (by linarith)
    have h2 : arctan (7⁻¹ : ℝ) ≤ 7⁻¹ := by
      have := le_tan (arctan_nonneg.2 (by norm_num : (0 : ℝ) ≤ 7⁻¹)) (arctan_lt_pi_div_two _)
      rwa [tan_arctan] at this
    rw [arctan_inv_of_pos (by norm_num : (0 : ℝ) < 7)] at h2
    rw [arctan_neg] at h1
    have e : sweepSquash τ * (4 * π) = 3 * (arctan (16 * τ + 1) - π / 4) := by
      rw [sweepSquash]
      field_simp
    nlinarith [pi_gt_three]

/-- The push is antitone, between zero and `2 π - 3 δ₀ / 4`, zero in the upper part and full
below `-1`. -/
theorem sweepPush_spec {δ₀ : ℝ} (hδ : δ₀ ≤ 1) : ContDiff ℝ ∞ (sweepPush δ₀) ∧
    Antitone (sweepPush δ₀) ∧ (∀ τ, sweepPush δ₀ τ ∈ Icc 0 (2 * π - 3 / 4 * δ₀)) ∧
    (∀ τ, -(1 / 2) ≤ τ → sweepPush δ₀ τ = 0) ∧
    ∀ τ ≤ -1, sweepPush δ₀ τ = 2 * π - 3 / 4 * δ₀ := by
  have hA : 0 ≤ 2 * π - 3 / 4 * δ₀ := by linarith [pi_gt_three]
  refine ⟨contDiff_const.mul (smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).neg).sub contDiff_const)),
    fun x y h => mul_le_mul_of_nonneg_left (smoothTransition.monotone (by linarith)) hA,
    fun τ => ⟨mul_nonneg hA (smoothTransition.nonneg _),
      mul_le_of_le_one_right hA (smoothTransition.le_one _)⟩, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · rw [sweepPush, smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · rw [sweepPush, smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The bump: smooth, periodic, between zero and one, one on the interval and, where it is not
zero, near it. -/
theorem sweepBump_spec {c e : ℝ} (hc : c ≤ 0) (he : 0 < e) (hce : -c / 2 + e < π) :
    ContDiff ℝ ∞ (sweepBump c e) ∧ Periodic (sweepBump c e) (2 * π) ∧
      (∀ u, sweepBump c e u ∈ Icc (0 : ℝ) 1) ∧ (∀ u ∈ Icc c 0, sweepBump c e u = 1) ∧
      ∀ u, sweepBump c e u ≠ 0 → ∃ k : ℤ, u - k * (2 * π) ∈ Ioo (c - e) e := by
  have hlt : cos (-c / 2 + e) < cos (c / 2) := by
    rw [← cos_neg (c / 2)]
    exact strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, hce.le⟩ (by linarith)
  refine ⟨(contDiff_smoothStep _ _).comp (contDiff_cos.comp (contDiff_id.sub contDiff_const)),
    fun u => ?_, fun u => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun u hu => smoothStep_of_ge hlt ?_, fun u hu => ?_⟩
  · simp only [sweepBump, show u + 2 * π - c / 2 = u - c / 2 + 2 * π by ring, cos_add_two_pi]
  · rw [← cos_abs (u - c / 2), ← cos_neg (c / 2)]
    exact strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, abs_le.2 ⟨by linarith [hu.1],
      by linarith [hu.2]⟩⟩ ⟨by linarith, by linarith⟩
        (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  · set k := toIcoDiv two_pi_pos (-π) (u - c / 2)
    set y := toIcoMod two_pi_pos (-π) (u - c / 2)
    have hy := toIcoMod_mem_Ico two_pi_pos (-π) (u - c / 2)
    have hk : u - c / 2 = y + k * (2 * π) := by
      rw [← zsmul_eq_mul]
      exact (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm
    refine ⟨k, ?_⟩
    by_contra hout
    refine hu (smoothStep_of_le hlt ?_)
    rw [hk, cos_add_int_mul_two_pi, ← cos_abs y]
    refine strictAntiOn_cos.antitoneOn ⟨by linarith, hce.le⟩
      ⟨abs_nonneg _, abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩ (not_lt.1 fun h => ?_)
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    exact hout ⟨by linarith, by linarith⟩

variable {δ₀ x₁ c e : ℝ}

/-- The coordinate stays within one turn. -/
theorem sweepAngle_mem (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hc : c ≤ 0) (he : 0 < e)
    (hce : -c / 2 + e < π) (p : ℝ × ℝ) : sweepAngle δ₀ x₁ c e p ∈
      Ioo (x₁ - 3 / 16 * δ₀) (x₁ + 2 * π - 3 / 16 * δ₀) := by
  obtain ⟨h1, h2⟩ := sweepSquash_spec.2.2.1 p.2
  obtain ⟨h3, h4⟩ := (sweepBump_spec hc he hce).2.2.1 p.1
  obtain ⟨h5, h6⟩ := (sweepPush_spec hδ1).2.2.1 p.2
  have := mul_nonneg h3 h5
  have := mul_le_of_le_one_left h5 h4
  simp only [sweepAngle]
  constructor <;> nlinarith

/-- The coordinate is smooth, periodic in the first variable and falls in the second. -/
theorem sweepAngle_spec (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hc : c ≤ 0) (he : 0 < e)
    (hce : -c / 2 + e < π) : ContDiff ℝ ∞ (sweepAngle δ₀ x₁ c e) ∧
      (∀ u τ, sweepAngle δ₀ x₁ c e (u + 2 * π, τ) = sweepAngle δ₀ x₁ c e (u, τ)) ∧
      (∀ u τ, ∃ d < 0, HasDerivAt (fun t => sweepAngle δ₀ x₁ c e (u, t)) d τ) ∧
      ∀ u τ, ((∃ k : ℤ, u - k * (2 * π) ∈ Icc c 0) ∨ -(1 / 2) ≤ τ) →
        sweepAngle δ₀ x₁ c e (u, τ) = sweepLine δ₀ x₁ τ := by
  obtain ⟨hq, hqd, -⟩ := sweepSquash_spec
  obtain ⟨hp, hpm, -, hp0, -⟩ := sweepPush_spec hδ1
  obtain ⟨hb, hbp, hb01, hb1, -⟩ := sweepBump_spec hc he hce
  refine ⟨(contDiff_const.sub (contDiff_const.mul (hq.comp contDiff_snd))).add
      ((hb.comp contDiff_fst).mul (hp.comp contDiff_snd)),
    fun u τ => by simp only [sweepAngle, hbp u], fun u τ => ?_, fun u τ h => ?_⟩
  · obtain ⟨d, hd, hdq⟩ := hqd τ
    refine ⟨-(δ₀ * d) + sweepBump c e u * deriv (sweepPush δ₀) τ, ?_,
      ((hdq.const_mul δ₀).const_sub x₁).add
        ((hp.differentiable (by simp) τ).hasDerivAt.const_mul (sweepBump c e u))⟩
    have h1 := mul_nonpos_of_nonneg_of_nonpos (hb01 u).1 (hpm.deriv_nonpos (x := τ))
    nlinarith
  · simp only [sweepAngle, sweepLine]
    rcases h with ⟨k, hk⟩ | h
    · rw [show u = u - k * (2 * π) + k * (2 * π) by ring, hbp.int_mul k, hb1 _ hk, one_mul]
    · rw [hp0 τ h, mul_zero]

/-- The line is smooth and falls from beyond the corner of the next window to the middle of this
one, at the height `-1 / 4` of which it is one height. -/
theorem sweepLine_spec (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) : ContDiff ℝ ∞ (sweepLine δ₀ x₁) ∧
    StrictAnti (sweepLine δ₀ x₁) ∧ (∀ τ, ∃ d < 0, HasDerivAt (sweepLine δ₀ x₁) d τ) ∧
    sweepLine δ₀ x₁ 0 = x₁ ∧ x₁ + 2 * π - δ₀ / 4 ≤ sweepLine δ₀ x₁ (-1) ∧
    (∀ τ, sweepLine δ₀ x₁ τ ∈ Ioo (x₁ - 3 / 16 * δ₀) (x₁ + 2 * π - 3 / 16 * δ₀)) ∧
    ∃ τ ∈ Ioo (-(1 / 2) : ℝ) 0, sweepLine δ₀ x₁ τ = x₁ + δ₀ / 4 := by
  obtain ⟨hq, hqd, hqr, hq0, hq5⟩ := sweepSquash_spec
  obtain ⟨hp, hpm, hpr, hp0, hp1⟩ := sweepPush_spec hδ1
  have hs : ContDiff ℝ ∞ (sweepLine δ₀ x₁) :=
    (contDiff_const.sub (contDiff_const.mul hq)).add hp
  have hd : ∀ τ, ∃ d < 0, HasDerivAt (sweepLine δ₀ x₁) d τ := fun τ => by
    obtain ⟨d, hd, hdq⟩ := hqd τ
    exact ⟨-(δ₀ * d) + deriv (sweepPush δ₀) τ, by nlinarith [hpm.deriv_nonpos (x := τ)],
      ((hdq.const_mul δ₀).const_sub x₁).add (hp.differentiable (by simp) τ).hasDerivAt⟩
  have hanti : StrictAnti (sweepLine δ₀ x₁) := strictAnti_of_deriv_neg fun τ => by
    obtain ⟨d, hd, h⟩ := hd τ
    rwa [h.deriv]
  have h0 : sweepLine δ₀ x₁ 0 = x₁ := by simp [sweepLine, hq0, hp0 0 (by norm_num)]
  refine ⟨hs, hanti, hd, h0, ?_, fun τ => ?_, ?_⟩
  · simp only [sweepLine, hp1 (-1) le_rfl]
    nlinarith [hq5 (-1) (by norm_num)]
  · obtain ⟨h1, h2⟩ := hqr τ
    obtain ⟨h3, h4⟩ := hpr τ
    simp only [sweepLine]
    constructor <;> nlinarith
  · have hhalf : x₁ + δ₀ / 2 ≤ sweepLine δ₀ x₁ (-(1 / 2)) := by
      simp only [sweepLine, hp0 (-(1 / 2)) le_rfl]
      nlinarith [hq5 (-(1 / 2)) le_rfl]
    exact intermediate_value_Ioo' (by norm_num) hs.continuous.continuousOn
      ⟨by rw [h0]; linarith, by linarith⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
