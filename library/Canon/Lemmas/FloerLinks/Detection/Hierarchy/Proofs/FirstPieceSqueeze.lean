/-
Lemmas only: pulling the plane in towards the unit circle near it.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Squeezing a collar of the unit circle

For `u` from zero to one the plane is pulled radially towards the unit circle between the radii
`1` and `1 + 2 a`.  At `u = 0` nothing moves and at `u = 1` the annulus `1/2 < r ≤ 1 + a` goes
onto the circle along its rays.  Outside the unit disc the differential is onto but where the
pull is complete.

## Main definitions

* `FloerLinks.Detection.squeeze`

## Main results

* `FloerLinks.Detection.surjective_fderiv_squeeze`
-/

noncomputable section

open Set Function Filter Topology Real
open scoped ContDiff

namespace FloerLinks.Detection

/-- The radius to which the radius `r` is pulled. -/
def squeezeRadius (a u r : ℝ) : ℝ :=
  r + u * smoothTransition (4 * r - 1) * ((1 - r) * (1 - smoothTransition ((r - 1) / a - 1)))

/-- The squeeze of the plane. -/
def squeeze (a u : ℝ) (w : ℂ) : ℂ := (squeezeRadius a u ‖w‖ / ‖w‖) • w

variable {a u : ℝ} {w : ℂ}

/-- At parameter zero radii stay. -/
theorem squeezeRadius_zero (a r : ℝ) : squeezeRadius a 0 r = r := by simp [squeezeRadius]

/-- Radii up to a quarter stay. -/
theorem squeezeRadius_of_le_quarter (a u : ℝ) {r : ℝ} (hr : r ≤ 1 / 4) :
    squeezeRadius a u r = r := by
  simp [squeezeRadius, smoothTransition.zero_of_nonpos (show 4 * r - 1 ≤ 0 by linarith)]

/-- The squeezed radius from one half on. -/
theorem squeezeRadius_of_half_le (a u : ℝ) {r : ℝ} (hr : 1 / 2 ≤ r) :
    squeezeRadius a u r = r + u * ((1 - r) * (1 - smoothTransition ((r - 1) / a - 1))) := by
  rw [squeezeRadius, smoothTransition.one_of_one_le (show 1 ≤ 4 * r - 1 by linarith), mul_one]

/-- Radii from `1 + 2 * a` on stay. -/
theorem squeezeRadius_of_outside (ha : 0 < a) (u : ℝ) {r : ℝ} (hr : 1 + 2 * a ≤ r) :
    squeezeRadius a u r = r := by
  have : 1 ≤ (r - 1) / a - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ ha]; linarith
  simp [squeezeRadius, smoothTransition.one_of_one_le this]

/-- At parameter one the radii from one half to `1 + a` become one. -/
theorem squeezeRadius_one_of_le (ha : 0 < a) {r : ℝ} (hr : 1 / 2 ≤ r) (hr' : r ≤ 1 + a) :
    squeezeRadius a 1 r = 1 := by
  have : (r - 1) / a - 1 ≤ 0 := by rw [sub_nonpos, div_le_one ha]; linarith
  rw [squeezeRadius_of_half_le a 1 hr, smoothTransition.zero_of_nonpos this]
  ring

/-- Radii from one on stay between one and themselves. -/
theorem squeezeRadius_mem_Icc (hu : u ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 1 ≤ r) :
    squeezeRadius a u r ∈ Icc 1 r := by
  rw [squeezeRadius_of_half_le a u (by linarith)]
  set s := smoothTransition ((r - 1) / a - 1)
  have hs0 : 0 ≤ s := smoothTransition.nonneg _
  have hs1 : s ≤ 1 := smoothTransition.le_one _
  have h : u * (1 - s) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hu.1 (by linarith), mul_le_one₀ hu.2 (by linarith) (by linarith)⟩
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 h.2) (sub_nonneg.2 hr)]
  · nlinarith [mul_nonneg h.1 (sub_nonneg.2 hr)]

/-- The pulled radius has positive derivative outside the unit circle but where the pull is
complete. -/
theorem exists_pos_hasDerivAt_squeezeRadius (ha : 0 < a) (hu : u ∈ Icc (0 : ℝ) 1) {r : ℝ}
    (hr : 1 ≤ r) (h : u < 1 ∨ 1 + a < r) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (squeezeRadius a u) d r := by
  set σ := fun s : ℝ => smoothTransition ((s - 1) / a - 1)
  have hσd : DifferentiableAt ℝ σ r :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.comp r
      (by fun_prop)
  have hσm : Monotone σ := fun s t hst => smoothTransition.monotone
    (sub_le_sub_right (div_le_div_of_nonneg_right (by linarith) ha.le) 1)
  have hd : HasDerivAt (fun s => s + u * ((1 - s) * (1 - σ s)))
      (1 + u * ((-1) * (1 - σ r) + (1 - r) * (-deriv σ r))) r :=
    (hasDerivAt_id r).add ((((hasDerivAt_id r).const_sub 1).mul
      (hσd.hasDerivAt.const_sub 1)).const_mul u)
  refine ⟨_, ?_, hd.congr_of_eventuallyEq ?_⟩
  · have h0 : 0 ≤ σ r := smoothTransition.nonneg _
    have h1 : σ r ≤ 1 := smoothTransition.le_one _
    have h2 : 0 ≤ deriv σ r := hσm.deriv_nonneg
    have h3 : u * (1 - σ r) < 1 := by
      rcases h with h | h
      · exact (mul_le_of_le_one_right hu.1 (by linarith)).trans_lt h
      · have : 0 < σ r := smoothTransition.pos_of_pos (by rw [sub_pos, lt_div_iff₀ ha]; linarith)
        exact (mul_le_of_le_one_left (by linarith) hu.2).trans_lt (by linarith)
    nlinarith [mul_nonneg (mul_nonneg hu.1 (sub_nonneg.2 hr)) h2]
  · filter_upwards [eventually_gt_nhds (show 1 / 2 < r by linarith)] with s hs
    exact squeezeRadius_of_half_le a u hs.le

/-- At parameter zero the squeeze is the identity. -/
theorem squeeze_zero (a : ℝ) (w : ℂ) : squeeze a 0 w = w := by
  rw [squeeze, squeezeRadius_zero]
  rcases eq_or_ne w 0 with rfl | h
  · simp
  · rw [div_self (norm_ne_zero_iff.2 h), one_smul]

/-- Points within a quarter of the centre stay. -/
theorem squeeze_of_le_quarter (a u : ℝ) (hw : ‖w‖ ≤ 1 / 4) : squeeze a u w = w := by
  rw [squeeze, squeezeRadius_of_le_quarter a u hw]
  rcases eq_or_ne w 0 with rfl | h
  · simp
  · rw [div_self (norm_ne_zero_iff.2 h), one_smul]

/-- Points from `1 + 2 * a` on stay. -/
theorem squeeze_of_outside (ha : 0 < a) (u : ℝ) (hw : 1 + 2 * a ≤ ‖w‖) : squeeze a u w = w := by
  rw [squeeze, squeezeRadius_of_outside ha u hw, div_self (by linarith), one_smul]

/-- At parameter one the points from one half to `1 + a` go to the circle on their rays. -/
theorem squeeze_one_of_le (ha : 0 < a) (h₁ : 1 / 2 ≤ ‖w‖) (h₂ : ‖w‖ ≤ 1 + a) :
    squeeze a 1 w = w / (‖w‖ : ℂ) := by
  rw [squeeze, squeezeRadius_one_of_le ha h₁ h₂, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one]
  ring

/-- Outside the disc the squeeze acts on the norm by the squeezed radius. -/
theorem norm_squeeze (hu : u ∈ Icc (0 : ℝ) 1) (hw : 1 ≤ ‖w‖) :
    ‖squeeze a u w‖ = squeezeRadius a u ‖w‖ := by
  have h := (squeezeRadius_mem_Icc (a := a) hu hw).1
  rw [squeeze, norm_smul, norm_of_nonneg (div_nonneg (by linarith) (by linarith)),
    div_mul_cancel₀ _ (by linarith)]

/-- A point outside the disc moves inwards and stays outside. -/
theorem norm_squeeze_mem_Icc (hu : u ∈ Icc (0 : ℝ) 1) (hw : 1 ≤ ‖w‖) :
    ‖squeeze a u w‖ ∈ Icc 1 ‖w‖ := by
  rw [norm_squeeze hu hw]
  exact squeezeRadius_mem_Icc hu hw

/-- The squeeze is smooth in both variables. -/
theorem contDiff_squeeze (a : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℂ => squeeze a p.1 p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases eq_or_ne p.2 0 with h | h
  · refine (contDiffAt_snd (𝕜 := ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_norm.comp continuous_snd)
      (continuous_const (y := (1 / 4 : ℝ)))).mem_nhds (show ‖p.2‖ < 1 / 4 by simp [h])] with q hq
    exact squeeze_of_le_quarter a q.1 (le_of_lt hq)
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => ‖q.2‖) p :=
    (contDiffAt_norm ℝ h).comp p contDiffAt_snd
  have hσ : ∀ {g : ℝ × ℂ → ℝ}, ContDiffAt ℝ ∞ g p →
      ContDiffAt ℝ ∞ (fun q => smoothTransition (g q)) p := fun hg =>
    smoothTransition.contDiffAt.comp p hg
  refine (ContDiffAt.div (?_) hn (norm_ne_zero_iff.2 h)).smul contDiffAt_snd
  exact hn.add ((contDiffAt_fst.mul (hσ ((contDiffAt_const.mul hn).sub contDiffAt_const))).mul
    ((contDiffAt_const.sub hn).mul (contDiffAt_const.sub (hσ (((hn.sub contDiffAt_const).div_const
      a).sub contDiffAt_const)))))

/-- The squeeze commutes with rotations. -/
theorem squeeze_mul_exp (a u t : ℝ) (w : ℂ) :
    squeeze a u ((Circle.exp t : ℂ) * w) = (Circle.exp t : ℂ) * squeeze a u w := by
  simp only [squeeze, norm_mul, Circle.norm_coe, one_mul, mul_smul_comm]

/-- The differential of a squeeze is onto outside the unit disc but where the pull is complete. -/
theorem surjective_fderiv_squeeze (ha : 0 < a) (hu : u ∈ Icc (0 : ℝ) 1) (hw : 1 ≤ ‖w‖)
    (h : u < 1 ∨ 1 + a < ‖w‖) : Surjective (fderiv ℝ (squeeze a u) w) := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by linarith)
  have hD : HasFDerivAt (squeeze a u) (fderiv ℝ (squeeze a u) w) w :=
    (((contDiff_squeeze a).comp (contDiff_prodMk_right u)).differentiable (by simp)
      w).hasFDerivAt
  set D := fderiv ℝ (squeeze a u) w
  obtain ⟨d, hd, hrad⟩ := exists_pos_hasDerivAt_squeezeRadius ha hu hw h
  have hk : 0 < squeezeRadius a u ‖w‖ / ‖w‖ :=
    div_pos (by linarith [(squeezeRadius_mem_Icc (a := a) hu hw).1]) (by linarith)
  -- along the ray
  have h₁ : D w = d • w := by
    have hl : HasDerivAt (fun t : ℝ => squeeze a u (t • w)) (D w) 1 := by
      have := hD.comp_hasDerivAt_of_eq (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const w) (by simp)
      rwa [one_smul] at this
    have hr : HasDerivAt (fun t : ℝ => (squeezeRadius a u (t * ‖w‖) / ‖w‖) • w)
        ((d * ‖w‖ / ‖w‖) • w) 1 := by
      have := hrad.comp_of_eq (1 : ℝ) (hasDerivAt_mul_const ‖w‖) (by simp)
      exact (this.div_const ‖w‖).smul_const w
    rw [mul_div_assoc, div_self (by linarith : ‖w‖ ≠ 0), mul_one] at hr
    refine hl.unique (hr.congr_of_eventuallyEq ?_)
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [squeeze, norm_smul, norm_of_nonneg ht.le, smul_smul]
    congr 1
    field_simp
  -- across it
  have h₂ : D (Complex.I * w) = (squeezeRadius a u ‖w‖ / ‖w‖) • (Complex.I * w) := by
    have he : ∀ c : ℂ, HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ) * c) (Complex.I * c) 0 :=
      fun c => by
        have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).mul_const c
        simpa [Circle.coe_exp] using this
    have hl : HasDerivAt (fun t : ℝ => squeeze a u ((Circle.exp t : ℂ) * w))
        (D (Complex.I * w)) 0 :=
      hD.comp_hasDerivAt_of_eq (0 : ℝ) (he w) (by simp)
    rw [show (fun t : ℝ => squeeze a u ((Circle.exp t : ℂ) * w)) =
      fun t : ℝ => (Circle.exp t : ℂ) * squeeze a u w from funext fun t => squeeze_mul_exp a u t w]
      at hl
    rw [hl.unique (he _), squeeze, mul_smul_comm]
  intro v
  refine ⟨((v / w).re / d) • w +
    ((v / w).im / (squeezeRadius a u ‖w‖ / ‖w‖)) • (Complex.I * w), ?_⟩
  rw [map_add, map_smul, map_smul, h₁, h₂, smul_smul, smul_smul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hk.ne', Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul,
    Complex.re_add_im, div_mul_cancel₀ _ hw0]

end FloerLinks.Detection

end
