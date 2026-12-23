/-
The smooth arcs of the strands before and after a slide.
-/
import Canon.Lemmas.Kirby.DualHandles.PageModel
import Canon.Lemmas.Kirby.DualHandles.SlideLoop
import Canon.Lemmas.Kirby.DualHandles.StrandPaths

/-!
# Blended strands

The level `σ` of a strand is its page angle in units of `1/1000` in the middle: for `|σ| ≤ 1/2` a
point of the smooth strand lies on the page of angle `σ/1000`.  Outside it is blended, first into
the plane at a small height, then into the height `4σ/5` of the straight strand.  The slid strand
has the translated flat point, which moves only for `|σ| < 13/50`.

## Main definitions

* `Kirby.DualHandles.slideHeight`, `Kirby.DualHandles.slideBlend`, `Kirby.DualHandles.slideTurn`,
  `Kirby.DualHandles.slideFlat`, `Kirby.DualHandles.blendPoint`.

## Main results

* `Kirby.DualHandles.blendHeight_sub_ge`: the blended strands rise.
* `Kirby.DualHandles.abs_slideTurn_sub_le`, `Kirby.DualHandles.slideFlat_of_le_abs`.
-/

open Real PolyLink
open scoped ContDiff

noncomputable section

namespace Kirby.DualHandles

/-! ### Horizontal parts -/

/-- The horizontal part is additive. -/
@[simp] theorem horiz_add (X Y : R3) : horiz (X + Y) = horiz X + horiz Y := by
  apply Complex.ext <;> simp [horiz]

/-- The horizontal part is homogeneous. -/
@[simp] theorem horiz_smul (c : ℝ) (X : R3) : horiz (c • X) = c • horiz X := by
  apply Complex.ext <;> simp [horiz]

/-- The horizontal part of a point over `h`. -/
@[simp] theorem horiz_levelPoint (h : ℂ) (z : ℝ) : horiz (levelPoint h z) = h := by
  apply Complex.ext <;> simp [horiz]

/-- A point from its horizontal part and height. -/
theorem levelPoint_horiz (X : R3) : levelPoint (horiz X) (X 2) = X := by
  refine PolyLink.ext3 ?_ ?_ ?_ <;> simp [horiz]

/-- The squared radius of a point. -/
theorem norm_sq_horiz (X : R3) : ‖horiz X‖ ^ 2 = X 0 ^ 2 + X 1 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, horiz]
  ring

/-- The point of a strand over `(x / 1000000, 0)`. -/
theorem vertPoint_eq_levelPoint (x : ℤ) (σ : ℝ) :
    vertPoint x σ = levelPoint ((x / 1000000 : ℝ) : ℂ) (4 / 5 * σ) := by
  refine PolyLink.ext3 ?_ ?_ ?_ <;> simp [vertPoint]

/-- The horizontal part of a page point is nearly the flat point. -/
theorem horiz_pagePoint (τ : ℝ) (h : ℂ) :
    horiz (pagePoint τ h) = (2 / pageDen τ (‖h‖ ^ 2)) • h := by
  obtain ⟨h0, h1⟩ := pagePoint_horiz τ h
  apply Complex.ext <;> simp [horiz, h0, h1]

/-! ### The height and the blend -/

/-- The height of the plane model at a level. -/
def slideHeight (σ : ℝ) : ℝ :=
  σ * (19 / 50000 + (4 / 5 - 19 / 50000) * smoothTransition ((σ ^ 2 - 25 / 64) / (11 / 64)))

/-- The share of the plane model at a level. -/
def slideBlend (σ : ℝ) : ℝ := smoothTransition ((σ ^ 2 - 1 / 4) / (9 / 64))

/-- The share lies between zero and one. -/
theorem slideBlend_mem (σ : ℝ) : slideBlend σ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- In the middle there is only the page. -/
theorem slideBlend_of_le {σ : ℝ} (h : |σ| ≤ 1 / 2) : slideBlend σ = 0 := by
  refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num))
  have := pow_le_pow_left₀ (abs_nonneg σ) h 2
  rw [sq_abs] at this
  linarith

/-- Near the ends there is only the plane. -/
theorem slideBlend_of_ge {σ : ℝ} (h : 3 / 4 ≤ |σ|) : slideBlend σ = 1 := by
  refine smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 ?_)
  have := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at this
  linarith

/-- In the middle the height is linear. -/
theorem slideHeight_of_le {σ : ℝ} (h : |σ| ≤ 5 / 8) : slideHeight σ = 19 / 50 * (σ / 1000) := by
  rw [slideHeight, smoothTransition.zero_of_nonpos]
  · ring
  · refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
    have := pow_le_pow_left₀ (abs_nonneg σ) h 2
    rw [sq_abs] at this
    linarith

/-- Near the ends the height is that of the strand. -/
theorem slideHeight_of_ge {σ : ℝ} (h : 3 / 4 ≤ |σ|) : slideHeight σ = 4 / 5 * σ := by
  rw [slideHeight, smoothTransition.one_of_one_le]
  · ring
  · refine (one_le_div (by norm_num)).2 ?_
    have := pow_le_pow_left₀ (by norm_num) h 2
    rw [sq_abs] at this
    linarith

/-- The height is odd. -/
theorem slideHeight_neg (σ : ℝ) : slideHeight (-σ) = -slideHeight σ := by
  simp [slideHeight]

/-- The height grows at the least rate `19/50000`. -/
theorem slideHeight_sub_ge {σ σ' : ℝ} (h : σ ≤ σ') :
    19 / 50000 * (σ' - σ) ≤ slideHeight σ' - slideHeight σ := by
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      19 / 50000 * (y - x) ≤ slideHeight y - slideHeight x := fun x y hx hxy => by
    have hT := smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right (pow_le_pow_left₀ hx hxy 2) (25 / 64))
        (by norm_num : (0 : ℝ) ≤ 11 / 64))
    have h0 := smoothTransition.nonneg ((y ^ 2 - 25 / 64) / (11 / 64))
    simp only [slideHeight]
    nlinarith [mul_le_mul_of_nonneg_left hT hx, mul_nonneg (sub_nonneg.2 hxy) h0]
  have h0 : slideHeight 0 = 0 := by simp [slideHeight]
  rcases le_or_gt 0 σ with hσ | hσ
  · exact key σ σ' hσ h
  · have k := key 0 (-σ) le_rfl (by linarith)
    rw [slideHeight_neg, h0] at k
    rcases le_or_gt 0 σ' with hσ' | hσ'
    · linarith [key 0 σ' le_rfl hσ']
    · have k' := key (-σ') (-σ) (by linarith) (by linarith)
      rw [slideHeight_neg, slideHeight_neg] at k'
      linarith

/-- The height of a blended point over squared radius `N`. -/
def blendHeight (σ N : ℝ) : ℝ :=
  (1 - slideBlend σ) * (pageSlope (σ / 1000) N * sin (σ / 1000)) + slideBlend σ * slideHeight σ

/-- The blended height is odd. -/
theorem blendHeight_neg (σ N : ℝ) : blendHeight (-σ) N = -blendHeight σ N := by
  simp [blendHeight, slideBlend, slideHeight_neg, pageSlope, pageDen, neg_div]
  ring

/-- Levels of a strand give small angles. -/
theorem abs_div_thousand_le {σ : ℝ} (h : |σ| ≤ 1) : |σ / 1000| ≤ 1 / 1000 := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- The blended height at a positive level grows. -/
theorem blendHeight_sub_ge_of_pos {N σ σ' : ℝ} (hN : N ∈ Set.Icc (1 / 4 : ℝ) (1 / 3))
    (h0 : 0 ≤ σ) (h : σ ≤ σ') (h1 : σ' ≤ 1) :
    2 / 10000 * (σ' - σ) ≤ blendHeight σ' N - blendHeight σ N := by
  have hσ := abs_div_thousand_le (abs_le.2 ⟨by linarith, by linarith⟩ : |σ| ≤ 1)
  have hσ' := abs_div_thousand_le (abs_le.2 ⟨by linarith, h1⟩ : |σ'| ≤ 1)
  set β := slideBlend σ with hβ
  set β' := slideBlend σ' with hβ'
  set P := pageSlope (σ / 1000) N * sin (σ / 1000) with hP
  set P' := pageSlope (σ' / 1000) N * sin (σ' / 1000) with hP'
  have hββ : β ≤ β' := smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right (pow_le_pow_left₀ h0 h 2) _) (by norm_num))
  have hPP : 329 / 1000 * ((σ' - σ) / 1000) ≤ P' - P := by
    have := pageHeight_sub_ge hσ hσ' hN.1 hN.2 hN.1 hN.2 (by linarith)
    rw [sub_self, abs_zero, mul_zero, sub_zero] at this
    rwa [sub_div]
  have hZZ := slideHeight_sub_ge h
  have hZP : P ≤ slideHeight σ := by
    obtain ⟨s1, s2⟩ := pageSlope_mem hσ hN.1 hN.2
    have hs : sin (σ / 1000) ≤ σ / 1000 := Real.sin_le (by linarith)
    have hZ := slideHeight_sub_ge h0
    simp only [slideHeight, zero_mul, sub_zero] at hZ
    have : 0 ≤ sin (σ / 1000) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.two_le_pi])
    calc P ≤ 3751 / 10000 * (σ / 1000) := mul_le_mul s2 hs this (by norm_num)
      _ ≤ slideHeight σ := by rw [slideHeight]; linarith
  have e : blendHeight σ' N - blendHeight σ N =
      (1 - β') * (P' - P) + β' * (slideHeight σ' - slideHeight σ) +
        (β' - β) * (slideHeight σ - P) := by
    simp only [blendHeight, ← hβ, ← hβ', ← hP, ← hP']
    ring
  obtain ⟨b0, b1⟩ := slideBlend_mem σ'
  rw [← hβ'] at b0 b1
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hPP (sub_nonneg.2 b1),
    mul_le_mul_of_nonneg_left hZZ b0, mul_nonneg (sub_nonneg.2 hββ) (sub_nonneg.2 hZP)]

/-- **The blended height grows** along a path whose squared radius moves slowly, and only in the
middle. -/
theorem blendHeight_sub_ge {N : ℝ → ℝ} {N₀ : ℝ} (hN : ∀ σ, N σ ∈ Set.Icc (1 / 4 : ℝ) (1 / 3))
    (hN₀ : ∀ σ, 1 / 2 ≤ |σ| → |σ| ≤ 1 → N σ = N₀)
    (hlip : ∀ σ σ', |N σ' - N σ| ≤ 13 / 100 * |σ' - σ|) {σ σ' : ℝ} (h0 : -1 ≤ σ) (h : σ ≤ σ')
    (h1 : σ' ≤ 1) :
    19 / 100000 * (σ' - σ) ≤ blendHeight σ' (N σ') - blendHeight σ (N σ) := by
  have hI : N₀ ∈ Set.Icc (1 / 4 : ℝ) (1 / 3) := hN₀ 1 (by norm_num) (by norm_num) ▸ hN 1
  have pos : ∀ x y : ℝ, 1 / 2 ≤ x → x ≤ y → y ≤ 1 →
      19 / 100000 * (y - x) ≤ blendHeight y (N y) - blendHeight x (N x) := fun x y hx hxy hy => by
    rw [hN₀ y (le_abs.2 (Or.inl (by linarith))) (abs_le.2 ⟨by linarith, hy⟩),
      hN₀ x (le_abs.2 (Or.inl hx)) (abs_le.2 ⟨by linarith, by linarith⟩)]
    linarith [blendHeight_sub_ge_of_pos hI (by linarith) hxy hy]
  have neg : ∀ x y : ℝ, -1 ≤ x → x ≤ y → y ≤ -(1 / 2) →
      19 / 100000 * (y - x) ≤ blendHeight y (N y) - blendHeight x (N x) := fun x y hx hxy hy => by
    rw [hN₀ y (le_abs.2 (Or.inr (by linarith))) (abs_le.2 ⟨by linarith, by linarith⟩),
      hN₀ x (le_abs.2 (Or.inr (by linarith))) (abs_le.2 ⟨hx, by linarith⟩)]
    have := blendHeight_sub_ge_of_pos hI (σ := -y) (σ' := -x) (by linarith) (by linarith)
      (by linarith)
    rw [blendHeight_neg, blendHeight_neg] at this
    linarith
  have mid : ∀ x y : ℝ, -(1 / 2) ≤ x → x ≤ y → y ≤ 1 / 2 →
      19 / 100000 * (y - x) ≤ blendHeight y (N y) - blendHeight x (N x) := fun x y hx hxy hy => by
    simp only [blendHeight, slideBlend_of_le (abs_le.2 ⟨hx, by linarith⟩ : |x| ≤ 1 / 2),
      slideBlend_of_le (abs_le.2 ⟨by linarith, hy⟩ : |y| ≤ 1 / 2), sub_zero, one_mul, zero_mul,
      add_zero]
    have hb := pageHeight_sub_ge (abs_div_thousand_le (abs_le.2 ⟨by linarith, by linarith⟩))
      (abs_div_thousand_le (abs_le.2 ⟨by linarith, by linarith⟩)) (hN x).1 (hN x).2 (hN y).1
      (hN y).2 (div_le_div_of_nonneg_right hxy (by norm_num))
    have hd := hlip x y
    rw [abs_of_nonneg (sub_nonneg.2 hxy)] at hd
    linarith
  -- glue the three intervals
  rcases le_total σ' (-(1 / 2)) with a | a
  · exact neg σ σ' h0 h a
  rcases le_total σ (-(1 / 2)) with b | b
  · have k1 := neg σ (-(1 / 2)) h0 b le_rfl
    rcases le_total σ' (1 / 2) with c | c
    · linarith [mid (-(1 / 2)) σ' le_rfl a c]
    · linarith [mid (-(1 / 2)) (1 / 2) le_rfl (by norm_num) le_rfl, pos (1 / 2) σ' le_rfl c h1]
  rcases le_total σ' (1 / 2) with c | c
  · exact mid σ σ' b h c
  rcases le_total σ (1 / 2) with d | d
  · linarith [mid σ (1 / 2) b d le_rfl, pos (1 / 2) σ' le_rfl c h1]
  · exact pos σ σ' d h h1

/-! ### The blended points -/

/-- The blended point over `h` at a level. -/
def blendPoint (σ : ℝ) (h : ℂ) : R3 :=
  (1 - slideBlend σ) • pagePoint (σ / 1000) h + slideBlend σ • levelPoint h (slideHeight σ)

/-- The height of a blended point. -/
theorem blendPoint_two (σ : ℝ) (h : ℂ) : blendPoint σ h 2 = blendHeight σ (‖h‖ ^ 2) := by
  simp [blendPoint, blendHeight, pagePoint_two]

/-- In the middle it is the page point. -/
theorem blendPoint_of_le {σ : ℝ} (hσ : |σ| ≤ 1 / 2) (h : ℂ) :
    blendPoint σ h = pagePoint (σ / 1000) h := by
  simp [blendPoint, slideBlend_of_le hσ]

/-- Near the ends it is the straight strand. -/
theorem blendPoint_of_ge {σ : ℝ} (hσ : 3 / 4 ≤ |σ|) (h : ℂ) :
    blendPoint σ h = levelPoint h (4 / 5 * σ) := by
  simp [blendPoint, slideBlend_of_ge hσ, slideHeight_of_ge hσ]

/-- The horizontal part of a blended point is nearly the flat point. -/
theorem exists_horiz_blendPoint {σ : ℝ} (hσ : |σ| ≤ 1) {h : ℂ}
    (hh : ‖h‖ ^ 2 ∈ Set.Icc (1 / 4 : ℝ) (1 / 3)) :
    ∃ G ∈ Set.Icc (1 : ℝ) (1000001 / 1000000), horiz (blendPoint σ h) = G • h := by
  obtain ⟨b0, b1⟩ := slideBlend_mem σ
  obtain ⟨d1, d2⟩ := pageDen_mem (abs_div_thousand_le hσ) hh.1 hh.2
  have hl : 1 ≤ 2 / pageDen (σ / 1000) (‖h‖ ^ 2) := (one_le_div (by linarith)).2 d2
  have hu : 2 / pageDen (σ / 1000) (‖h‖ ^ 2) ≤ 1000001 / 1000000 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨(1 - slideBlend σ) * (2 / pageDen (σ / 1000) (‖h‖ ^ 2)) + slideBlend σ,
    ⟨by nlinarith, by nlinarith⟩, ?_⟩
  simp only [blendPoint, horiz_add, horiz_smul, horiz_pagePoint, horiz_levelPoint, smul_smul,
    add_smul]

/-- The blended strand is smooth. -/
theorem contDiff_blendPoint {h : ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (hh0 : ∀ σ, h σ ≠ 0)
    (hh1 : ∀ σ, ‖h σ‖ ≤ 1) : ContDiff ℝ ∞ fun σ => blendPoint σ (h σ) := by
  have hN : ContDiff ℝ ∞ fun σ => ‖h σ‖ ^ 2 := hh.norm_sq ℝ
  have hpow : ContDiff ℝ ∞ fun σ : ℝ => σ ^ 2 := contDiff_id.pow 2
  have hb : ContDiff ℝ ∞ slideBlend := smoothTransition.contDiff.comp
    ((hpow.sub contDiff_const).div_const _)
  have hZ : ContDiff ℝ ∞ slideHeight := contDiff_id.mul (contDiff_const.add
    (contDiff_const.mul (smoothTransition.contDiff.comp ((hpow.sub contDiff_const).div_const _))))
  have hD : ContDiff ℝ ∞ fun σ => pageDen (σ / 1000) (‖h σ‖ ^ 2) := by
    unfold pageDen
    exact (contDiff_const.add hN).add ((contDiff_const.sub hN).mul
      (Real.contDiff_cos.comp (contDiff_id.div_const _)))
  have hD0 : ∀ σ, pageDen (σ / 1000) (‖h σ‖ ^ 2) ≠ 0 := fun σ => by
    have h0 : 0 < ‖h σ‖ ^ 2 := pow_pos (norm_pos_iff.2 (hh0 σ)) 2
    have h1 : ‖h σ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hh1 σ)
    have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (σ / 1000)) (sub_nonneg.2 h1)
    unfold pageDen
    linarith
  have hre : ContDiff ℝ ∞ fun σ => (h σ).re := Complex.reCLM.contDiff.comp hh
  have him : ContDiff ℝ ∞ fun σ => (h σ).im := Complex.imCLM.contDiff.comp hh
  have hsin : ContDiff ℝ ∞ fun σ : ℝ => sin (σ / 1000) :=
    Real.contDiff_sin.comp (contDiff_id.div_const _)
  refine contDiff_euclidean.2 fun j => ?_
  have hj0 : ContDiff ℝ ∞ fun σ => (1 - slideBlend σ) *
      (2 / pageDen (σ / 1000) (‖h σ‖ ^ 2) * (h σ).re) + slideBlend σ * (h σ).re :=
    ((contDiff_const.sub hb).mul ((contDiff_const.div hD hD0).mul hre)).add (hb.mul hre)
  have hj1 : ContDiff ℝ ∞ fun σ => (1 - slideBlend σ) *
      (2 / pageDen (σ / 1000) (‖h σ‖ ^ 2) * (h σ).im) + slideBlend σ * (h σ).im :=
    ((contDiff_const.sub hb).mul ((contDiff_const.div hD hD0).mul him)).add (hb.mul him)
  have hj2 : ContDiff ℝ ∞ fun σ => (1 - slideBlend σ) * (pageSlope (σ / 1000) (‖h σ‖ ^ 2) *
      sin (σ / 1000)) + slideBlend σ * slideHeight σ := by
    unfold pageSlope
    exact ((contDiff_const.sub hb).mul (((contDiff_const.sub hN).div hD hD0).mul hsin)).add
      (hb.mul hZ)
  fin_cases j
  · simpa [blendPoint, (pagePoint_horiz _ _).1] using hj0
  · simpa [blendPoint, (pagePoint_horiz _ _).2] using hj1
  · simpa [blendPoint, pagePoint_two] using hj2

/-! ### The translated flat points -/

/-- The angle of the slide at a level. -/
def slideTurn (σ : ℝ) : ℝ := slideAngle (1000 * sin (σ / 1000))

/-- The flat point of the slid strand at a level. -/
def slideFlat (x : ℤ) (σ : ℝ) : ℂ := flatOfPole (slidPole (slideTurn σ) (strandPole x))

/-- The angle of the slide is near the piecewise linear one. -/
theorem abs_slideTurn_sub_le {σ : ℝ} (hσ : |σ| ≤ 1) :
    |slideTurn σ - rampAngle σ| ≤ 131 / 10000 := by
  have ha := abs_div_thousand_le hσ
  have hb := Real.sin_bound (x := σ / 1000) (by linarith)
  have h3 : |σ / 1000| ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) ha 3
  have h5 : |σ / 1000| ^ 5 ≤ (1 / 1000) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) ha 5
  have hc : |(σ / 1000) ^ 3| ≤ (1 / 1000) ^ 3 := by rwa [abs_pow]
  have hw : |1000 * sin (σ / 1000) - σ| ≤ 1 / 2000000 := by
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    obtain ⟨c1, c2⟩ := abs_le.1 hc
    rw [abs_le]
    constructor <;> linarith
  have h1 := abs_slideAngle_diff_le σ (1000 * sin (σ / 1000))
  have h2 := abs_slideAngle_sub_le σ
  have hπ : 4 * π * |1000 * sin (σ / 1000) - σ| ≤ 4 * 3.15 * (1 / 2000000) :=
    mul_le_mul (by linarith [Real.pi_lt_d2]) hw (abs_nonneg _) (by norm_num)
  unfold slideTurn
  calc _ ≤ |slideAngle (1000 * sin (σ / 1000)) - slideAngle σ| + |slideAngle σ - rampAngle σ| :=
        abs_sub_le _ _ _
    _ ≤ _ := by linarith

variable {x : ℤ}

/-- The offset of a strand is small. -/
theorem abs_strandPole_sub_le (hx : 535000 ≤ x ∧ x ≤ 545000) :
    |strandPole x - slideRadius| ≤ 23 / 1000 := by
  obtain ⟨h1, h2⟩ := strandPole_mem hx
  rw [abs_le]
  constructor <;> linarith

/-- The squared radius of a slid strand. -/
theorem norm_sq_slideFlat_mem (hx : 535000 ≤ x ∧ x ≤ 545000) (σ : ℝ) :
    ‖slideFlat x σ‖ ^ 2 ∈ Set.Icc (28 / 100 : ℝ) (30 / 100) :=
  norm_sq_flat_slidPole_mem (abs_strandPole_sub_le hx) _

/-- The squared radius of a slid strand moves slowly. -/
theorem abs_norm_sq_slideFlat_sub_le (hx : 535000 ≤ x ∧ x ≤ 545000) (σ σ' : ℝ) :
    |‖slideFlat x σ'‖ ^ 2 - ‖slideFlat x σ‖ ^ 2| ≤ 13 / 100 * |σ' - σ| := by
  refine (abs_flat_slidPole_sub_le (abs_strandPole_sub_le hx) _ _).trans ?_
  have h := abs_slideAngle_diff_le (1000 * sin (σ / 1000)) (1000 * sin (σ' / 1000))
  have hs : |1000 * sin (σ' / 1000) - 1000 * sin (σ / 1000)| ≤ |σ' - σ| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
    have := Real.abs_sin_sub_sin_le (σ' / 1000) (σ / 1000)
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000)] at this
    linarith [mul_div_cancel₀ |σ' - σ| (by norm_num : (1000 : ℝ) ≠ 0)]
  have hπ : 4 * π * |1000 * sin (σ' / 1000) - 1000 * sin (σ / 1000)| ≤
      4 * 3.15 * |σ' - σ| :=
    mul_le_mul (by linarith [Real.pi_lt_d2]) hs (abs_nonneg _) (by norm_num)
  unfold slideTurn
  linarith [abs_nonneg (σ' - σ)]

/-- Outside the middle the flat point is that of the strand. -/
theorem slideFlat_of_le_abs (hx : 535000 ≤ x ∧ x ≤ 545000) {σ : ℝ} (h0 : 13 / 50 ≤ |σ|)
    (h1 : |σ| ≤ 1) : slideFlat x σ = ((x / 1000000 : ℝ) : ℂ) := by
  have hq : slidPole (slideTurn σ) (strandPole x) = (strandPole x : ℂ) := by
    have hs : ∀ y : ℝ, 13 / 50 ≤ y → y ≤ 1 → 251 / 1000 ≤ 1000 * sin (y / 1000) := fun y a b => by
      have := sin_sub_ge (σ := 0) (τ := y / 1000) (by norm_num)
        (abs_div_thousand_le (abs_le.2 ⟨by linarith, b⟩)) (by linarith)
      rw [Real.sin_zero] at this
      linarith
    rcases le_abs.1 h0 with h | h
    · rw [slideTurn, slideAngle_of_ge (hs σ h (abs_le.1 h1).2)]
      simp [slidPole, Complex.ext_iff]
    · have := hs (-σ) h (by linarith [(abs_le.1 h1).1])
      rw [neg_div, Real.sin_neg] at this
      rw [slideTurn, slideAngle_of_le (by linarith)]
      simp [slidPole, Complex.ext_iff]
  have hc : (0 : ℝ) < x / 1000000 := by
    have : (535000 : ℝ) ≤ x := by exact_mod_cast hx.1
    positivity
  have hr : 0 < strandPole x := by
    have := (strandPole_mem hx).1
    unfold slideRadius at this
    linarith
  have hr2 : 0 ≤ (3 / ((x : ℝ) / 1000000) ^ 2 - 5) / 4 := (Real.sqrt_pos.1 hr).le
  rw [slideFlat, hq, flatOfPole, Complex.norm_of_nonneg hr.le,
    show strandPole x ^ 2 = (3 / ((x : ℝ) / 1000000) ^ 2 - 5) / 4 from Real.sq_sqrt hr2,
    show 3 / (4 * ((3 / ((x : ℝ) / 1000000) ^ 2 - 5) / 4) + 5) = ((x : ℝ) / 1000000) ^ 2 by
      field_simp; simp,
    Real.sqrt_sq hc.le, Complex.real_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr.ne']

/-- The squared radius of a straight strand. -/
theorem sq_strand_mem (hx : 535000 ≤ x ∧ x ≤ 545000) :
    ‖((x / 1000000 : ℝ) : ℂ)‖ ^ 2 ∈ Set.Icc (28 / 100 : ℝ) (30 / 100) := by
  rw [← slideFlat_of_le_abs (σ := 1) hx (by norm_num) (by norm_num)]
  exact norm_sq_slideFlat_mem hx 1

/-- The slid flat point is smooth. -/
theorem contDiff_slideFlat (hx : 535000 ≤ x ∧ x ≤ 545000) : ContDiff ℝ ∞ (slideFlat x) := by
  have hψ : ContDiff ℝ ∞ slideTurn := contDiff_slideAngle.comp
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const _)))
  have hy : ContDiff ℝ ∞ fun σ => slidPole (slideTurn σ) (strandPole x) :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      (((contDiff_const.mul (Real.contDiff_cos.comp hψ)).add contDiff_const).prodMk
        (contDiff_const.mul (Real.contDiff_sin.comp hψ)))
  refine contDiff_iff_contDiffAt.2 fun σ => ?_
  have hn : 0 < ‖slidPole (slideTurn σ) (strandPole x)‖ :=
    lt_of_lt_of_le (by norm_num) (norm_slidPole_mem (abs_strandPole_sub_le hx) _).1
  have hN : ContDiffAt ℝ ∞ (fun σ => ‖slidPole (slideTurn σ) (strandPole x)‖) σ :=
    hy.contDiffAt.norm ℝ (norm_pos_iff.1 hn)
  have hd : (4 * ‖slidPole (slideTurn σ) (strandPole x)‖ ^ 2 + 5) ≠ 0 := by positivity
  show ContDiffAt ℝ ∞ (fun σ => (√(3 / (4 * ‖slidPole (slideTurn σ) (strandPole x)‖ ^ 2 + 5)) /
    ‖slidPole (slideTurn σ) (strandPole x)‖) • slidPole (slideTurn σ) (strandPole x)) σ
  exact (((contDiffAt_const.div ((contDiffAt_const.mul (hN.pow 2)).add contDiffAt_const) hd).sqrt
    (div_ne_zero three_ne_zero hd)).div hN hn.ne').smul hy.contDiffAt

end Kirby.DualHandles

end
