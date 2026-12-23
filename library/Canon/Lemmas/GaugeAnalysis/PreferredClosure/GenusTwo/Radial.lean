/-
A radial homeomorphism of a disc with a hole off the centre onto a round annulus.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Centring a hole of the disc

Along each ray from the point `-1/2` the segment from the circle of radius `1/6` about that point to
the unit circle is carried affinely onto the segment from the circle of radius `1/3` about the
origin to the unit circle.  This identifies the unit disc without that hole with the round annulus.

## Main definitions

* `GaugeAnalysis.GenusTwoModel.centreHole`, `GaugeAnalysis.GenusTwoModel.uncentreHole`: the two maps.
-/

open Complex

noncomputable section

namespace GaugeAnalysis.GenusTwoModel

/-- The vector over its length, stopped near zero. -/
def unitPart (v : ℂ) : ℂ := (max ‖v‖ (1 / 100))⁻¹ • v

/-- Along the direction `e` the distance from `-1/2` to the unit circle. -/
def rimDist (e : ℂ) : ℝ := e.re / 2 + √(e.re ^ 2 / 4 + 3 / 4)

/-- The hole about `-1/2` centred. -/
def centreHole (w : ℂ) : ℂ :=
  (1 / 3 + 2 / 3 * (‖w + 1 / 2‖ - 1 / 6) / (rimDist (unitPart (w + 1 / 2)) - 1 / 6)) •
    unitPart (w + 1 / 2)

/-- The centred hole moved back. -/
def uncentreHole (z : ℂ) : ℂ :=
  -(1 / 2) + (1 / 6 + 3 / 2 * (‖z‖ - 1 / 3) * (rimDist (unitPart z) - 1 / 6)) • unitPart z

/-- A direction has length at most one. -/
theorem norm_unitPart_le (v : ℂ) : ‖unitPart v‖ ≤ 1 := by
  rw [unitPart, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity), mul_one]
  exact le_max_left _ _

/-- The rim is more than the radius of the hole away. -/
theorem lt_rimDist {e : ℂ} (he : ‖e‖ ≤ 1) : 1 / 6 < rimDist e := by
  have h := abs_le.1 ((Complex.abs_re_le_norm e).trans he)
  have h1 : (1 : ℝ) / 6 - e.re / 2 < √(e.re ^ 2 / 4 + 3 / 4) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith
  unfold rimDist
  linarith

/-- The denominator of the centring is positive. -/
theorem rimDist_sub_pos (v : ℂ) : 0 < rimDist (unitPart v) - 1 / 6 :=
  sub_pos.2 (lt_rimDist (norm_unitPart_le v))

/-- Directions are continuous. -/
theorem continuous_unitPart : Continuous unitPart :=
  ((continuous_norm.max continuous_const).inv₀ fun v =>
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne').smul continuous_id

/-- The distance to the rim is continuous. -/
theorem continuous_rimDist : Continuous rimDist := by
  unfold rimDist
  fun_prop

/-- Centring is continuous. -/
theorem continuous_centreHole : Continuous centreHole := by
  have hv : Continuous fun w : ℂ => w + 1 / 2 := by fun_prop
  have hu := continuous_unitPart.comp hv
  exact (continuous_const.add ((continuous_const.mul (hv.norm.sub continuous_const)).div
    ((continuous_rimDist.comp hu).sub continuous_const) fun w =>
      (rimDist_sub_pos _).ne')).smul hu

/-- Moving back is continuous. -/
theorem continuous_uncentreHole : Continuous uncentreHole :=
  continuous_const.add ((continuous_const.add ((continuous_const.mul
    (continuous_norm.sub continuous_const)).mul
      ((continuous_rimDist.comp continuous_unitPart).sub continuous_const))).smul
        continuous_unitPart)

/-- Away from zero a direction is the vector over its length. -/
theorem unitPart_eq {v : ℂ} (hv : 1 / 100 ≤ ‖v‖) : unitPart v = ‖v‖⁻¹ • v := by
  rw [unitPart, max_eq_left hv]

/-- Away from zero a direction has length one. -/
theorem norm_unitPart {v : ℂ} (hv : 1 / 100 ≤ ‖v‖) : ‖unitPart v‖ = 1 := by
  rw [unitPart_eq hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]

/-- A positive multiple of a unit vector has that vector as direction. -/
theorem unitPart_smul {e : ℂ} (he : ‖e‖ = 1) {t : ℝ} (ht : 1 / 100 ≤ t) :
    unitPart (t • e) = e := by
  have hn : ‖t • e‖ = t := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [unitPart_eq (by rw [hn]; exact ht), hn, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]

/-- Away from zero a vector is its length times its direction. -/
theorem norm_smul_unitPart {v : ℂ} (hv : 1 / 100 ≤ ‖v‖) : ‖v‖ • unitPart v = v := by
  rw [unitPart_eq hv, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]

/-- Along a direction the inside of the unit circle is that before the rim. -/
theorem sq_norm_ray {e : ℂ} (he : ‖e‖ = 1) (t : ℝ) :
    1 - ‖-(1 / 2) + t • e‖ ^ 2 = (rimDist e - t) * (t + (rimDist e - e.re)) ∧
      0 < rimDist e - e.re := by
  have h1 : e.re * e.re + e.im * e.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, he, one_pow]
  have h2 := Real.sq_sqrt (show 0 ≤ e.re ^ 2 / 4 + 3 / 4 by positivity)
  constructor
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [rimDist, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    norm_num
    linear_combination (-(t ^ 2)) * h1 - h2
  · have h3 : e.re / 2 < √(e.re ^ 2 / 4 + 3 / 4) := Real.lt_sqrt_of_sq_lt (by nlinarith)
    unfold rimDist
    linarith

/-- Centring on the disc without the hole: the radii, the rim, and the inverse. -/
theorem centreHole_spec {w : ℂ} (hh : 1 / 6 ≤ ‖w + 1 / 2‖) :
    1 / 3 ≤ ‖centreHole w‖ ∧ (‖centreHole w‖ = 1 / 3 ↔ ‖w + 1 / 2‖ = 1 / 6) ∧
      (‖centreHole w‖ ≤ 1 ↔ ‖w‖ ≤ 1) ∧ (‖centreHole w‖ = 1 ↔ ‖w‖ = 1) ∧
        uncentreHole (centreHole w) = w := by
  set e := unitPart (w + 1 / 2) with he
  set d := ‖w + 1 / 2‖ with hd
  have hD := rimDist_sub_pos (w + 1 / 2)
  rw [← he] at hD
  set r := 1 / 3 + 2 / 3 * (d - 1 / 6) / (rimDist e - 1 / 6) with hr
  have he1 : ‖e‖ = 1 := norm_unitPart (by linarith)
  have hr3 : 1 / 3 ≤ r := le_add_of_nonneg_right (div_nonneg (by linarith) hD.le)
  have hn : ‖centreHole w‖ = r := by
    show ‖r • e‖ = r
    rw [norm_smul, he1, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hw : w = -(1 / 2) + d • e := by
    rw [norm_smul_unitPart (by linarith)]
    ring
  obtain ⟨hray, hpos⟩ := sq_norm_ray he1 d
  rw [← hw] at hray
  have hrd : 1 - r = 2 / 3 * (rimDist e - d) / (rimDist e - 1 / 6) := by
    rw [hr, show rimDist e - d = rimDist e - 1 / 6 - (d - 1 / 6) by ring]
    generalize rimDist e - 1 / 6 = D at hD
    field_simp
    ring
  have hd0 : 0 < d + (rimDist e - e.re) := by linarith
  have hwn := norm_nonneg w
  refine ⟨hn ▸ hr3, ?_, ?_, ?_, ?_⟩
  · rw [hn, hr, add_eq_left, div_eq_zero_iff, or_iff_left hD.ne', mul_eq_zero,
      or_iff_right (by norm_num), sub_eq_zero]
  · rw [hn, ← sub_nonneg, hrd, le_div_iff₀ hD, zero_mul]
    constructor
    · intro h
      nlinarith [mul_nonneg (show 0 ≤ rimDist e - d by linarith) hd0.le]
    · intro h
      have : 0 ≤ rimDist e - d := nonneg_of_mul_nonneg_left
        (show 0 ≤ (rimDist e - d) * (d + (rimDist e - e.re)) by nlinarith) hd0
      linarith
  · rw [hn]
    constructor
    · intro h
      have h1 : rimDist e - d = 0 := by
        rw [h, sub_self] at hrd
        have := (div_eq_zero_iff.1 hrd.symm).resolve_right hD.ne'
        linarith
      rw [h1, zero_mul] at hray
      nlinarith
    · intro h
      rw [h, one_pow, sub_self] at hray
      have h1 := (mul_eq_zero.1 hray.symm).resolve_right hd0.ne'
      rw [h1, mul_zero, zero_div] at hrd
      linarith
  · have hc : centreHole w = r • e := rfl
    have h1 : 3 / 2 * (r - 1 / 3) * (rimDist e - 1 / 6) = d - 1 / 6 := by
      rw [hr]
      generalize rimDist e - 1 / 6 = D at hD
      field_simp
      ring
    rw [uncentreHole, hn, hc, unitPart_smul he1 (by linarith), h1, add_sub_cancel]
    exact hw.symm

/-- Moving back on the annulus: it lands outside the hole and is a right inverse. -/
theorem uncentreHole_spec {z : ℂ} (hz : 1 / 3 ≤ ‖z‖) :
    1 / 6 ≤ ‖uncentreHole z + 1 / 2‖ ∧ centreHole (uncentreHole z) = z := by
  set e := unitPart z with he
  set r := ‖z‖
  have hD := rimDist_sub_pos z
  rw [← he] at hD
  set d := 1 / 6 + 3 / 2 * (r - 1 / 3) * (rimDist e - 1 / 6) with hd
  have he1 : ‖e‖ = 1 := norm_unitPart (by linarith)
  have hd6 : 1 / 6 ≤ d := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hD.le)
  have hv : uncentreHole z + 1 / 2 = d • e := by
    show -(1 / 2) + d • e + 1 / 2 = _
    ring
  have hn : ‖uncentreHole z + 1 / 2‖ = d := by
    rw [hv, norm_smul, he1, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  refine ⟨hn ▸ hd6, ?_⟩
  have h1 : 1 / 3 + 2 / 3 * (d - 1 / 6) / (rimDist e - 1 / 6) = r := by
    rw [hd]
    generalize rimDist e - 1 / 6 = D at hD
    field_simp
    ring
  rw [centreHole, hn, hv, unitPart_smul he1 (by linarith), h1]
  exact norm_smul_unitPart (by linarith)

end GaugeAnalysis.GenusTwoModel

end
