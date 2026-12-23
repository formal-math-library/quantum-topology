import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Fourier
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Translation
import Canon.StateIntegral.Basic

/-!
# The deformed state integral of the figure-eight knot

The integral of `exp (2πhe₂z) Φ(-z + ihe₁) / Φ(z)` over a horizontal line does not depend on its
height while it converges, and is continuous at `e = 0`, where it is the state integral of the
figure-eight knot.  Here `2h = b + b⁻¹`.

## Main results

* `FurtherTheory.FigureEight.ratioIntegral_eq`: independence of the height.
* `FurtherTheory.FigureEight.tendsto_ratioIntegral`: continuity in the deformation.
* `FurtherTheory.FigureEight.ratioIntegral_zero`: the state integral of the figure-eight knot.
-/

noncomputable section

open MeasureTheory Complex StateIntegral Filter QuantisationTheory.FiveTwo
open scoped Real Topology

namespace FurtherTheory.FigureEight

variable {b : ℂ} {Y κ σ σ' e₁ e₂ : ℝ}

/-- The deformed ratio of quantum dilogarithms. -/
def ratioKernel (b : ℂ) (e₁ e₂ : ℝ) (z : ℂ) : ℂ :=
  exp (2 * π * halfWidth b * e₂ * z) * faddeevPhiC b (-z + halfWidth b * e₁ * I) /
    faddeevPhiC b z

/-- The integral of the deformed ratio over the line at the height `σ`. -/
def ratioIntegral (b : ℂ) (σ e₁ e₂ : ℝ) : ℂ :=
  ∫ t : ℝ, ratioKernel b e₁ e₂ ((t : ℂ) + halfWidth b * σ * I)

/-- The heights are in a closed substrip and the deformed ratio decays at both ends. -/
structure IsRatioHeight (Y κ σ e₁ e₂ : ℝ) : Prop where
  /-- The height of the denominator. -/
  den_le : |σ| ≤ Y
  /-- The height of the numerator. -/
  num_le : |e₁ - σ| ≤ Y
  /-- The decay on the left. -/
  left_le : κ ≤ e₁ + e₂ - σ
  /-- The decay on the right. -/
  right_le : κ ≤ -(e₂ + σ)

/-- The deformed ratio is holomorphic where both arguments are in the strip. -/
theorem differentiableAt_ratioKernel (hb : IsParameter b) {z : ℂ}
    (h1 : |z.im| < halfWidth b) (h2 : |halfWidth b * e₁ - z.im| < halfWidth b) :
    DifferentiableAt ℂ (ratioKernel b e₁ e₂) z := by
  have h2' : |(-z + halfWidth b * e₁ * I).im| < halfWidth b := by
    convert h2 using 2
    simp
    ring
  unfold ratioKernel
  exact ((by fun_prop : DifferentiableAt ℂ
    (fun q => exp (2 * π * halfWidth b * e₂ * q)) z).mul
      (DifferentiableAt.comp (g := faddeevPhiC b) z (hb.differentiableAt_faddeevPhiC h2')
        (by fun_prop))).div (hb.differentiableAt_faddeevPhiC h1) (hb.faddeevPhiC_ne_zero h1)

/-- The heights of an admissible line are those of the strip. -/
theorem IsRatioHeight.abs_im_lt (hb : IsParameter b) (hY : Y < 1) (h : IsRatioHeight Y κ σ e₁ e₂)
    (t : ℝ) : |((t : ℂ) + halfWidth b * σ * I).im| < halfWidth b ∧
      |halfWidth b * e₁ - ((t : ℂ) + halfWidth b * σ * I).im| < halfWidth b := by
  refine ⟨hb.abs_im_lt (h.den_le.trans_lt hY), ?_⟩
  convert hb.abs_im_lt (h.num_le.trans_lt hY) (r := t) using 2
  simp
  ring

/-- The deformed ratio is continuous along an admissible line. -/
theorem continuous_ratioKernel (hb : IsParameter b) (hY : Y < 1) (h : IsRatioHeight Y κ σ e₁ e₂) :
    Continuous fun t : ℝ => ratioKernel b e₁ e₂ ((t : ℂ) + halfWidth b * σ * I) :=
  continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := ratioKernel b e₁ e₂)
    (differentiableAt_ratioKernel hb (h.abs_im_lt hb hY t).1 (h.abs_im_lt hb hY t).2).continuousAt
    (by fun_prop)

/-- The deformed ratio is bounded by an exponential on closed substrips. -/
theorem exists_norm_ratioKernel_le (hb : IsParameter b) (hY : Y < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (κ σ e₁ e₂ : ℝ), IsRatioHeight Y κ σ e₁ e₂ → ∀ t : ℝ,
      ‖ratioKernel b e₁ e₂ ((t : ℂ) + halfWidth b * σ * I)‖ ≤
        K * Real.exp (-(2 * π * halfWidth b * κ) * |t|) := by
  set h := halfWidth b with hh
  have h0 : 0 < h := hb.halfWidth_pos
  obtain ⟨K, hK0, hK⟩ := hb.exists_bound_faddeevPhiC (Y := Y * h) (by nlinarith)
  refine ⟨K * K, by positivity, fun κ σ e₁ e₂ hc t => ?_⟩
  have him : ∀ a : ℝ, |a| ≤ Y → ∀ r : ℝ, |((r : ℂ) + h * a * I).im| ≤ Y * h := fun a ha r => by
    simp only [add_im, ofReal_im, mul_im, mul_re, ofReal_re, I_re, I_im, mul_one, mul_zero,
      zero_mul, add_zero, sub_zero, zero_add]
    rw [abs_mul, abs_of_pos h0, mul_comm]
    exact mul_le_mul_of_nonneg_right ha h0.le
  have b1 := (hK _ (him _ hc.num_le (-t))).1
  have b2 := (hK _ (him _ hc.den_le t)).2
  simp only [add_re, ofReal_re, add_im, ofReal_im, mul_im, mul_re, I_re, I_im, mul_one, mul_zero,
    zero_mul, add_zero, sub_zero, zero_add] at b1 b2
  rw [ratioKernel, ← hh, show -((t : ℂ) + h * σ * I) + h * e₁ * I =
      ((-t : ℝ) : ℂ) + h * (e₁ - σ : ℝ) * I by push_cast; ring,
    div_eq_mul_inv, norm_mul, norm_mul, norm_exp]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left b1 (Real.exp_pos _).le) b2 (norm_nonneg _)
    (by positivity)).trans ?_
  rw [show ∀ a p q k : ℝ, a * (k * p) * (k * q) = k * k * (a * p * q) from
    fun a p q k => by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hL : e₂ * t - max (-t) 0 * (e₁ - σ) + max t 0 * σ ≤ -(κ * |t|) := by
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, abs_of_nonpos ht, max_eq_left (by linarith)]
      nlinarith [mul_le_mul_of_nonpos_right hc.left_le ht]
    · rw [max_eq_left ht, abs_of_nonneg ht, max_eq_right (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hc.right_le ht]
  simp [mul_re, mul_im]
  nlinarith [mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * π * h)]

/-- Slightly beyond a segment of admissible heights the heights are admissible for half the
constant. -/
theorem isRatioHeight_segment (hY1 : Y < 1) (h : IsRatioHeight Y κ σ e₁ e₂)
    (h' : IsRatioHeight Y κ σ' e₁ e₂) {η s : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ (1 - Y) / 8)
    (hη2 : η ≤ κ / 8) (hs : -η ≤ s) (hs' : s ≤ 1 + η) :
    IsRatioHeight ((1 + Y) / 2) (κ / 2) (σ + s * (σ' - σ)) e₁ e₂ := by
  have a := abs_le.1 h.den_le
  have a' := abs_le.1 h'.den_le
  have b1 := abs_le.1 h.num_le
  have b1' := abs_le.1 h'.num_le
  have hd : |σ' - σ| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hd' := abs_le.1 hd
  have key : ∀ c d u : ℝ, |c| = 1 → c * σ + d ≤ u → c * σ' + d ≤ u →
      c * (σ + s * (σ' - σ)) + d ≤ u + 2 * η := fun c d u hc hu hu' => by
    have hcd : |c * (σ' - σ)| ≤ 2 := by rw [abs_mul, hc, one_mul]; exact hd
    rw [abs_le] at hcd
    rcases le_total s 0 with hs0 | hs0
    · nlinarith
    rcases le_total s 1 with hs1 | hs1
    · nlinarith
    · nlinarith
  have k1 : |(1 : ℝ)| = 1 := abs_one
  have k2 : |(-1 : ℝ)| = 1 := by norm_num
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [key (-1) 0 Y k2 (by linarith) (by linarith)]
  · linarith [key 1 0 Y k1 (by linarith) (by linarith)]
  · linarith [key 1 (-e₁) Y k1 (by linarith) (by linarith)]
  · linarith [key (-1) e₁ Y k2 (by linarith) (by linarith)]
  · linarith [key 1 (-(e₁ + e₂)) (-κ) k1 (by linarith [h.left_le]) (by linarith [h'.left_le])]
  · linarith [key 1 e₂ (-κ) k1 (by linarith [h.right_le]) (by linarith [h'.right_le])]

/-- **The integral does not depend on the height.** -/
theorem ratioIntegral_eq (hb : IsParameter b) (hY : Y < 1) (hκ : 0 < κ)
    (h : IsRatioHeight Y κ σ e₁ e₂) (h' : IsRatioHeight Y κ σ' e₁ e₂) :
    ratioIntegral b σ e₁ e₂ = ratioIntegral b σ' e₁ e₂ := by
  set H := halfWidth b with hH
  have h0 : 0 < H := hb.halfWidth_pos
  set η := min ((1 - Y) / 8) (κ / 8)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  obtain ⟨K, hK0, hK⟩ := exists_norm_ratioKernel_le hb (Y := (1 + Y) / 2) (by linarith)
  have hd : |σ' - σ| ≤ 2 := by
    have := abs_le.1 h.den_le
    have := abs_le.1 h'.den_le
    rw [abs_le]; constructor <;> linarith
  let g : ℂ → ℝ → ℂ := fun τ t =>
    ratioKernel b e₁ e₂ ((t : ℂ) + H * σ * I + τ * (H * (σ' - σ) : ℝ))
  have hg : ∀ (τ : ℂ) (t : ℝ), g τ t = ratioKernel b e₁ e₂
      (((t + H * (σ' - σ) * τ.re : ℝ) : ℂ) + H * (σ + τ.im * (σ' - σ) : ℝ) * I) := fun τ t => by
    simp only [g]
    congr 1
    conv_lhs => rw [← re_add_im τ]
    push_cast; ring
  have hgood : ∀ τ ∈ segmentBand η, IsRatioHeight ((1 + Y) / 2) (κ / 2)
      (σ + τ.im * (σ' - σ)) e₁ e₂ := fun τ hτ =>
    isRatioHeight_segment hY h h' hη.le (min_le_left _ _) (min_le_right _ _) hτ.2.1.le hτ.2.2.le
  have key := integral_eq_of_translation (g := g) (μ := (volume : Measure ℝ)) hη
    (fun τ hτ => ?_)
    (bound := fun t => K * Real.exp (2 * π * H * (κ / 2) * (2 * H * η)) *
      Real.exp (-(2 * π * H * (κ / 2)) * |t|))
    ((integrable_exp_neg_mul_abs (by positivity)).const_mul _)
    (fun t τ hτ => ⟨?_, ?_⟩) (fun τ hτ => ?_)
  · have e0 : g 0 = fun t : ℝ => ratioKernel b e₁ e₂ ((t : ℂ) + H * σ * I) := funext fun t => by
      rw [hg]; simp
    have e1 : g I = fun t : ℝ => ratioKernel b e₁ e₂ ((t : ℂ) + H * σ' * I) :=
      funext fun t => by rw [hg]; simp
    rwa [e0, e1] at key
  · rw [show g τ = _ from funext (hg τ)]
    exact ((continuous_ratioKernel hb (by linarith) (hgood τ hτ)).comp
      (continuous_id.add continuous_const)).aestronglyMeasurable
  · obtain ⟨h1, h2⟩ := (hgood τ hτ).abs_im_lt hb (by linarith) (t + H * (σ' - σ) * τ.re)
    have e : (t : ℂ) + H * σ * I + τ * (H * (σ' - σ) : ℝ) =
        ((t + H * (σ' - σ) * τ.re : ℝ) : ℂ) + H * (σ + τ.im * (σ' - σ) : ℝ) * I := by
      conv_lhs => rw [← re_add_im τ]
      push_cast; ring
    refine DifferentiableAt.comp (g := ratioKernel b e₁ e₂) τ
      (differentiableAt_ratioKernel hb ?_ ?_) (by fun_prop)
    · rw [e]; exact h1
    · rw [e]; exact h2
  · rw [hg, mul_assoc K, ← Real.exp_add]
    refine (hK _ _ _ _ (hgood τ hτ) _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le)
    rw [← hH]
    have h1 : |H * (σ' - σ) * τ.re| ≤ 2 * H * η := by
      rw [abs_mul, abs_mul, abs_of_pos h0]
      nlinarith [mul_le_mul hd hτ.1.le (abs_nonneg τ.re) (by norm_num)]
    have h2 := abs_sub_abs_le_abs_sub t (-(H * (σ' - σ) * τ.re))
    rw [abs_neg, sub_neg_eq_add] at h2
    nlinarith [mul_le_mul_of_nonneg_left
      (show |t| - 2 * H * η ≤ |t + H * (σ' - σ) * τ.re| by linarith)
      (by positivity : (0 : ℝ) ≤ 2 * π * H * (κ / 2))]
  · simp only [hg, mul_I_re, mul_I_im, ofReal_re, ofReal_im, neg_zero, mul_zero, add_zero]
    exact integral_add_right_eq_self
      (fun t : ℝ => ratioKernel b e₁ e₂ ((t : ℂ) + H * (σ + τ.im * (σ' - σ) : ℝ) * I)) _

/-- Small deformations are admissible at the heights in `(-1, 0)`. -/
theorem isRatioHeight_of_abs_le (hσ : σ < 0) (hσ1 : -1 < σ)
    (h1 : |e₁| ≤ min (-σ) (1 + σ) / 4) (h2 : |e₂| ≤ min (-σ) (1 + σ) / 4) :
    IsRatioHeight (1 - min (-σ) (1 + σ) / 2) (min (-σ) (1 + σ) / 2) σ e₁ e₂ := by
  have m1 := min_le_left (-σ) (1 + σ)
  have m2 := min_le_right (-σ) (1 + σ)
  have m0 : 0 < min (-σ) (1 + σ) := lt_min (by linarith) (by linarith)
  rw [abs_le] at h1 h2
  constructor <;> (try rw [abs_le]) <;> (try constructor) <;> linarith

/-- The integral is continuous in small deformations. -/
theorem tendsto_ratioIntegral (hb : IsParameter b) (hσ : σ < 0) (hσ1 : -1 < σ) {T : Type*}
    {L : Filter T} [L.IsCountablyGenerated] {f₁ f₂ : T → ℝ} (h₁ : Tendsto f₁ L (𝓝 0))
    (h₂ : Tendsto f₂ L (𝓝 0)) :
    Tendsto (fun a => ratioIntegral b σ (f₁ a) (f₂ a)) L (𝓝 (ratioIntegral b σ 0 0)) := by
  set m := min (-σ) (1 + σ)
  have m0 : 0 < m := lt_min (by linarith) (by linarith)
  obtain ⟨K, hK0, hK⟩ := exists_norm_ratioKernel_le hb (Y := 1 - m / 2) (by linarith)
  have hev : ∀ᶠ a in L, IsRatioHeight (1 - m / 2) (m / 2) σ (f₁ a) (f₂ a) := by
    have hn : ∀ f : T → ℝ, Tendsto f L (𝓝 0) → ∀ᶠ a in L, |f a| ≤ m / 4 := fun f hf =>
      hf.abs.eventually (eventually_le_nhds (by rw [abs_zero]; linarith))
    filter_upwards [hn _ h₁, hn _ h₂] with a k1 k2
    exact isRatioHeight_of_abs_le hσ hσ1 k1 k2
  have hH := hb.halfWidth_pos
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => K * Real.exp (-(2 * π * halfWidth b * (m / 2)) * |t|))
    (hev.mono fun a ha => (continuous_ratioKernel hb (by linarith) ha).aestronglyMeasurable)
    (hev.mono fun a ha => Eventually.of_forall fun t => hK _ _ _ _ ha t)
    ((integrable_exp_neg_mul_abs (by positivity)).const_mul K)
    (Eventually.of_forall fun t => ?_)
  set z : ℂ := (t : ℂ) + halfWidth b * σ * I
  have hzim : |z.im| < halfWidth b := hb.abs_im_lt (by rw [abs_lt]; constructor <;> linarith)
  unfold ratioKernel
  refine (Tendsto.mul (Tendsto.comp ((by fun_prop : Continuous fun e : ℝ =>
      exp (2 * π * halfWidth b * e * z)).tendsto 0) h₂) ?_).div tendsto_const_nhds
      (hb.faddeevPhiC_ne_zero hzim)
  exact Tendsto.comp (g := faddeevPhiC b)
    (hb.differentiableAt_faddeevPhiC (by simpa using hzim)).continuousAt
    (((by fun_prop : Continuous fun e : ℝ => -z + halfWidth b * e * I).tendsto 0).comp h₁)

/-- **The undeformed integral** is the state integral of the figure-eight knot. -/
theorem ratioIntegral_zero {b : ℝ} (hb : 0 < b) (ε : ℝ) :
    ratioIntegral (b : ℂ) (-(ε / halfWidth (b : ℂ))) 0 0 = dilogRatioIntegral b ε := by
  have h : halfWidth (b : ℂ) ≠ 0 := (isParameter_ofReal hb).halfWidth_pos.ne'
  rw [dilogRatioIntegral, ← integral_neg_eq_self (dilogRatioIntegrand b ε) volume, ratioIntegral]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have e : (t : ℂ) + halfWidth (b : ℂ) * (-(ε / halfWidth (b : ℂ)) : ℝ) * I =
      -(((-t : ℝ) : ℂ) + ε * I) := by
    have : (halfWidth (b : ℂ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h
    push_cast
    field_simp
    ring
  simp only [ratioKernel, e, dilogRatioIntegrand, AndersenKashaev.faddeevPhiC_ofReal hb, neg_neg,
    ofReal_zero, mul_zero, zero_mul, exp_zero, one_mul, add_zero]

end FurtherTheory.FigureEight

end
