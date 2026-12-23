/-
Ellipses of the plane picture moved onto the oval.
-/
import Canon.Lemmas.Lasagna.Twist.Winding.Oval

/-!
# Moving an ellipse onto the oval

The oval of the plane picture is the zero set of `8 y² / (x + 1 + √7) + x² - 2 r x`, which grows
along the rays from `1 / 2`.  So does the equation of an ellipse with axes along the coordinates
round this point, and so does every convex combination of the two.  Hence the ellipse is moved
onto the oval by a supported family that stays off any two points of the real axis where the two
equations have the same sign.

## Main definitions and results

* `Lasagna.Winding.ovalEquation`: the equation, continued over the whole plane.
* `Lasagna.Winding.ovalEquation_eq_zero_iff`: its zeros are the oval.
* `Lasagna.Winding.exists_isSupportedFamily_oval`: the motion.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.Winding

/-- The factor `x + 1 + √7` of the oval, continued to a positive function of the line. -/
def ovalFactor (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 5 / 2) * (x + 1 + Real.sqrt 7) +
    (1 - Real.smoothTransition (x + 5 / 2))

/-- The equation of the oval. -/
def ovalEquation (w : ℂ) : ℝ :=
  8 * w.im ^ 2 / ovalFactor w.re + w.re ^ 2 - 2 * ovalRadius * w.re

/-- `√7` lies between `5 / 2` and `3`. -/
theorem sqrt_seven_mem : 5 / 2 < Real.sqrt 7 ∧ Real.sqrt 7 < 3 :=
  ⟨by rw [Real.lt_sqrt] <;> norm_num, by rw [Real.sqrt_lt'] <;> norm_num⟩

theorem ovalFactor_eq {x : ℝ} (h : -3 / 2 ≤ x) : ovalFactor x = x + 1 + Real.sqrt 7 := by
  rw [ovalFactor, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem ovalFactor_pos (x : ℝ) : 0 < ovalFactor x := by
  have h0 := Real.smoothTransition.nonneg (x + 5 / 2)
  have h1 := Real.smoothTransition.le_one (x + 5 / 2)
  rcases h0.lt_or_eq with h | h
  · have hx : 0 < x + 5 / 2 := by
      by_contra hle
      exact h.ne' (Real.smoothTransition.zero_of_nonpos (not_lt.1 hle))
    rw [ovalFactor]
    nlinarith [sqrt_seven_mem.1]
  · rw [ovalFactor, ← h]
    norm_num

theorem contDiff_ovalEquation : ContDiff ℝ ∞ ovalEquation := by
  have hr : ContDiff ℝ ∞ fun w : ℂ => w.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ fun w : ℂ => w.im := Complex.imCLM.contDiff
  have ht : ContDiff ℝ ∞ fun w : ℂ => Real.smoothTransition (w.re + 5 / 2) :=
    Real.smoothTransition.contDiff.comp (hr.add contDiff_const)
  have hf : ContDiff ℝ ∞ fun w : ℂ => ovalFactor w.re :=
    (ht.mul ((hr.add contDiff_const).add contDiff_const)).add (contDiff_const.sub ht)
  exact (((contDiff_const.mul (hi.pow 2)).div hf fun w => (ovalFactor_pos _).ne').add
    (hr.pow 2)).sub (contDiff_const.mul hr)

/-- **The zeros of the equation are the oval.** -/
theorem ovalEquation_eq_zero_iff {w : ℂ} : ovalEquation w = 0 ↔ w ∈ range ovalPoint := by
  have hr := ovalRadius_pos
  have key : 0 ≤ w.re → (ovalEquation w = 0 ↔ cubic w.re = 8 * (1 - w.im ^ 2)) := fun hx => by
    have hpos : 0 < w.re + 1 + Real.sqrt 7 := by linarith [sqrt_seven_mem.1]
    rw [ovalEquation, ovalFactor_eq (by linarith), cubic_eq]
    field_simp
    constructor <;> intro h <;> linarith
  refine ⟨fun h => ?_, ?_⟩
  · have h' : w.re * (w.re - 2 * ovalRadius) ≤ 0 := by
      have : 0 ≤ 8 * w.im ^ 2 / ovalFactor w.re := div_nonneg (by positivity) (ovalFactor_pos _).le
      rw [ovalEquation] at h
      nlinarith
    have hx : 0 ≤ w.re := by
      by_contra hneg
      nlinarith
    have h8 := (key hx).1 h
    refine mem_range_ovalPoint_iff.2 ⟨by linarith, ?_⟩
    rw [bandLevel, heightBump_eq (by linarith [le_cubic hx]), h8]
    ring
  · rintro ⟨θ, rfl⟩
    exact (key (by rw [re_ovalPoint]; exact (ovalRe_mem θ).1)).2 (cubic_ovalPoint θ)

/-- The coordinates along a ray from `1 / 2`. -/
theorem ray_apply (w : ℂ) (s : ℝ) :
    (w + s • (w - ((1 / 2 : ℝ) : ℂ))).re = w.re + s * (w.re - 1 / 2) ∧
      (w + s • (w - ((1 / 2 : ℝ) : ℂ))).im = w.im + s * w.im := by
  constructor <;> simp

/-- **The equation of the oval grows along the rays from `1 / 2`.** -/
theorem fderiv_ovalEquation_ray {w : ℂ} (hw : -3 / 2 < w.re) :
    fderiv ℝ ovalEquation w (w - ((1 / 2 : ℝ) : ℂ)) =
      ovalEquation w - (1 / 4 - ovalRadius) + (w.re - 1 / 2) ^ 2 +
        8 * w.im ^ 2 * (3 / 2 + Real.sqrt 7) / (w.re + 1 + Real.sqrt 7) ^ 2 := by
  have hd : 0 < w.re + 1 + Real.sqrt 7 := by linarith [sqrt_seven_mem.1]
  have h1 := (contDiff_ovalEquation.differentiable (by simp) w).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const (w - ((1 / 2 : ℝ) : ℂ))).const_add w) (by simp)
  have hre : HasDerivAt (fun s : ℝ => w.re + s * (w.re - 1 / 2)) (w.re - 1 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w.re - 1 / 2)).const_add w.re
  have him : HasDerivAt (fun s : ℝ => w.im + s * w.im) w.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.im).const_add w.im
  have h2 := (((him.pow 2).const_mul 8).div ((hre.add_const 1).add_const (Real.sqrt 7))
    (by simpa using hd.ne')).add (hre.pow 2) |>.sub (hre.const_mul (2 * ovalRadius))
  have he : (ovalEquation ∘ fun s : ℝ => w + id s • (w - ((1 / 2 : ℝ) : ℂ))) =ᶠ[𝓝 0]
      fun s : ℝ => 8 * (w.im + s * w.im) ^ 2 / (w.re + s * (w.re - 1 / 2) + 1 + Real.sqrt 7) +
        (w.re + s * (w.re - 1 / 2)) ^ 2 - 2 * ovalRadius * (w.re + s * (w.re - 1 / 2)) := by
    filter_upwards [hre.continuousAt.eventually (eventually_gt_nhds
      (show -3 / 2 < w.re + 0 * (w.re - 1 / 2) by simpa using hw))] with s hs
    simp only [ovalEquation, Function.comp_apply, id_eq, (ray_apply w s).1, (ray_apply w s).2,
      ovalFactor_eq hs.le]
  have key := h1.unique ((h2.congr_of_eventuallyEq he))
  rw [one_smul] at key
  rw [key, ovalEquation, ovalFactor_eq hw.le]
  simp only [Pi.pow_apply, zero_mul, add_zero]
  norm_num
  field_simp
  ring

/-- The equation of an ellipse grows along the rays from `1 / 2`. -/
theorem fderiv_ellipse_ray (k m R : ℝ) (w : ℂ) :
    fderiv ℝ (fun z : ℂ => (k * z.re - m) ^ 2 + z.im ^ 2 - R ^ 2) w (w - ((1 / 2 : ℝ) : ℂ)) =
      ((k * w.re - m) ^ 2 + w.im ^ 2 - R ^ 2) - ((k / 2 - m) ^ 2 - R ^ 2) +
        k ^ 2 * (w.re - 1 / 2) ^ 2 + w.im ^ 2 := by
  have hr : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
  have hi : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
  have h : HasFDerivAt (fun z : ℂ => (k * z.re - m) ^ 2 + z.im ^ 2 - R ^ 2) _ w :=
    (((hr.const_mul k).sub_const m).pow 2).add (hi.pow 2) |>.sub_const (R ^ 2)
  rw [h.fderiv]
  simp
  ring

/-- The zeros of the combinations stay in a rectangle. -/
theorem mem_of_combination_eq_zero {k m R t : ℝ} {w : ℂ} (hR : R ^ 2 ≤ 1)
    (hx : ∀ x : ℝ, (k * x - m) ^ 2 ≤ R ^ 2 → -3 / 2 < x ∧ x < 5 / 2) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (1 - t) * ((k * w.re - m) ^ 2 + w.im ^ 2 - R ^ 2) + t * ovalEquation w = 0) :
    -3 / 2 < w.re ∧ w.re < 5 / 2 ∧ |w.im| ≤ 2 := by
  have hr := ovalRadius_pos
  have hr2 : 2 * ovalRadius < 2 := by simp only [ovalRadius]; linarith [sqrt_seven_mem.2]
  have hcomb : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - t) * a + t * b := fun ha hb =>
    convex_Ioi (0 : ℝ) ha hb (by linarith [ht.2]) ht.1 (by ring)
  have hy : 0 ≤ 8 * w.im ^ 2 / ovalFactor w.re :=
    div_nonneg (by positivity) (ovalFactor_pos _).le
  have hb : -3 / 2 < w.re ∧ w.re < 5 / 2 := by
    by_contra hout
    have ha : 0 < (k * w.re - m) ^ 2 + w.im ^ 2 - R ^ 2 := by
      by_contra hle
      exact hout (hx _ (by nlinarith))
    have hb : 0 < ovalEquation w := by
      simp only [ovalEquation]
      rcases not_and_or.1 hout with h | h <;> nlinarith
    exact (hcomb ha hb).ne' h
  refine ⟨hb.1, hb.2, ?_⟩
  have hf := ovalFactor_eq hb.1.le
  by_contra hbig
  have hy4 : 4 < w.im ^ 2 := by nlinarith [sq_abs w.im, not_le.1 hbig]
  have hq : w.im ^ 2 ≤ 8 * w.im ^ 2 / ovalFactor w.re := by
    rw [le_div_iff₀ (ovalFactor_pos _), hf]
    nlinarith [sqrt_seven_mem.2]
  refine (hcomb (show 0 < (k * w.re - m) ^ 2 + w.im ^ 2 - R ^ 2 by nlinarith) ?_).ne' h
  simp only [ovalEquation]
  nlinarith [sq_nonneg (w.re - ovalRadius)]

/-- **An ellipse is moved onto the oval** off two points of the real axis where the two equations
have the same sign. -/
theorem exists_isSupportedFamily_oval {k m R : ℝ}
    (hR : R ^ 2 ≤ 1) (hc : (k / 2 - m) ^ 2 < R ^ 2)
    (hx : ∀ x : ℝ, (k * x - m) ^ 2 ≤ R ^ 2 → -3 / 2 < x ∧ x < 5 / 2) {p₁ p₂ : ℝ}
    (h₁ : 0 < ((k * p₁ - m) ^ 2 - R ^ 2) * (p₁ ^ 2 - 2 * ovalRadius * p₁))
    (h₂ : 0 < ((k * p₂ - m) ^ 2 - R ^ 2) * (p₂ ^ 2 - 2 * ovalRadius * p₂)) :
    ∃ θ, Manifold.IsSupportedFamily ({(p₁ : ℂ), (p₂ : ℂ)}ᶜ : Set ℂ) θ ∧
      ∀ w, Real.sign (ovalEquation (θ 1 w)) =
        Real.sign ((k * w.re - m) ^ 2 + w.im ^ 2 - R ^ 2) := by
  set e : ℂ → ℝ := fun w => (k * w.re - m) ^ 2 + w.im ^ 2 - R ^ 2
  set G : ℝ → ℂ → ℝ := fun t w => (1 - t) * e w + t * ovalEquation w
  have he : ContDiff ℝ ∞ e :=
    ((((contDiff_const.mul Complex.reCLM.contDiff).sub contDiff_const).pow 2).add
      (Complex.imCLM.contDiff.pow 2)).sub contDiff_const
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℂ => G p.1 p.2 :=
    ((contDiff_const.sub contDiff_fst).mul (he.comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_ovalEquation.comp contDiff_snd))
  have hcomb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - t) * a + t * b :=
    fun t ht a b ha hb => convex_Ioi (0 : ℝ) ha hb (by linarith [ht.2]) ht.1 (by ring)
  have hpunct : ∀ p : ℝ, 0 < ((k * p - m) ^ 2 - R ^ 2) * (p ^ 2 - 2 * ovalRadius * p) →
      ∀ t ∈ Icc (0 : ℝ) 1, G t (p : ℂ) ≠ 0 := by
    intro p hp t ht h
    simp only [G, e, ovalEquation, Complex.ofReal_re, Complex.ofReal_im] at h
    norm_num at h
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hp with ⟨a, b⟩ | ⟨a, b⟩
    · linarith [hcomb t ht a b]
    · linarith [hcomb t ht (neg_pos.2 a) (neg_pos.2 b)]
  have htr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, G t w = 0 →
      fderiv ℝ (G t) w (w - ((1 / 2 : ℝ) : ℂ)) ≠ 0 := by
    intro t ht w h
    obtain ⟨hwl, -, -⟩ := mem_of_combination_eq_zero hR hx ht h
    have hd : fderiv ℝ (G t) w = (1 - t) • fderiv ℝ e w + t • fderiv ℝ ovalEquation w :=
      (((he.differentiable (by simp) w).hasFDerivAt.const_mul (1 - t)).add
        ((contDiff_ovalEquation.differentiable (by simp) w).hasFDerivAt.const_mul t)).fderiv
    rw [hd, add_apply, smul_apply, smul_apply,
      fderiv_ovalEquation_ray hwl, fderiv_ellipse_ray, smul_eq_mul, smul_eq_mul]
    have hcen := hcomb t ht (sub_pos.2 hc) (show 0 < ovalRadius - 1 / 4 by
      simp only [ovalRadius]; linarith [sqrt_seven_mem.1])
    have : 0 ≤ (1 - t) * (k ^ 2 * (w.re - 1 / 2) ^ 2 + w.im ^ 2) :=
      mul_nonneg (by linarith [ht.2]) (by positivity)
    have : 0 ≤ t * ((w.re - 1 / 2) ^ 2 +
        8 * w.im ^ 2 * (3 / 2 + Real.sqrt 7) / (w.re + 1 + Real.sqrt 7) ^ 2) :=
      mul_nonneg ht.1 (by positivity)
    simp only [G, e] at h
    intro h0
    linarith
  obtain ⟨θ, hθ, hs⟩ := exists_isSupportedFamily_of_zeros hG
    (O := ({(p₁ : ℂ), (p₂ : ℂ)}ᶜ : Set ℂ)) (B := Icc (-3 / 2 : ℝ) (5 / 2) ×ℂ Icc (-2 : ℝ) 2)
    ((Set.toFinite _).isClosed.isOpen_compl) (isCompact_Icc.reProdIm isCompact_Icc)
    (fun t ht w _ h => by
      rintro (rfl | rfl)
      · exact hpunct p₁ h₁ t ht h
      · exact hpunct p₂ h₂ t ht h)
    (fun t ht w h => by
      obtain ⟨a, b, c⟩ := mem_of_combination_eq_zero hR hx ht h
      exact Or.inl ⟨⟨a.le, b.le⟩, abs_le.1 c⟩)
    (v := fun w => w - ((1 / 2 : ℝ) : ℂ)) (contDiff_id.sub contDiff_const)
    fun t ht w _ h => htr t ht w h
  exact ⟨θ, hθ, fun w => by simpa [G, e] using hs w⟩

end Lasagna.Winding

end
