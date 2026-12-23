/-
Turning four directions to the axes, and maps that send rays along them.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.Topology.OrientationPreserving
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Maps of the plane along four rays

Four directions in cyclic order are turned to the four half axes by moving the angles, which is a
homotopy through maps without further zeros.  So a map of a disc that fixes the centre, sends
the half axes into four such rays in their order and nothing else onto them preserves
orientation, and sends each quarter between two rays.

## Main results

* `FloerTheory.BorderedUniqueness.exists_angleShift`: the turning.
* `FloerTheory.BorderedUniqueness.isOrientationPreservingAt_of_rays`: the orientation.
-/

open scoped Real Topology
open Set Filter Metric HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A point turned by a function of its direction. -/
def turnBy (δ : Real.Angle → ℝ) (w : ℂ) : ℂ :=
  w * Complex.exp ((δ (Complex.arg w : Real.Angle) : ℂ) * Complex.I)

theorem norm_turnBy (δ : Real.Angle → ℝ) (w : ℂ) : ‖turnBy δ w‖ = ‖w‖ := by
  rw [turnBy, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem turnBy_eq_zero {δ : Real.Angle → ℝ} {w : ℂ} : turnBy δ w = 0 ↔ w = 0 := by
  rw [← norm_eq_zero, norm_turnBy, norm_eq_zero]

/-- A continuous turning is continuous, also at the centre. -/
theorem continuous_turnBy {δ : Real.Angle → ℝ} (hδ : Continuous δ) : Continuous (turnBy δ) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · rw [ContinuousAt, turnBy_eq_zero.2 rfl]
    refine squeeze_zero_norm (a := fun v : ℂ => ‖v‖) (fun v => (norm_turnBy δ v).le) ?_
    exact tendsto_norm_zero
  · exact continuousAt_id.mul ((Complex.continuous_ofReal.continuousAt.comp
      (hδ.continuousAt.comp (Complex.continuousAt_arg_coe_angle hw))).mul continuousAt_const).cexp

theorem turnBy_polar {δ : Real.Angle → ℝ} {r θ : ℝ} (hr : 0 < r) :
    turnBy δ ((((r : ℝ) : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I))) =
        (((r : ℝ) : ℂ) * Complex.exp (((θ + δ θ : ℝ) : ℂ) * Complex.I)) := by
  have h : (Complex.arg ((((r : ℝ) : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I))) : Real.Angle) =
      θ := by
    have := Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr (θ : Real.Angle)
    rwa [Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.ofReal_cos, Complex.ofReal_sin,
      ← Complex.exp_mul_I] at this
  simp only [turnBy, h, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The step from zero to one over `[a, b]`. -/
private def ramp (a b θ : ℝ) : ℝ := max 0 (min 1 ((θ - a) / (b - a)))

/-- Four directions in their order can be turned continuously to the half axes, no other
direction going to an axis. -/
theorem exists_angleShift {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hda : d < a + 2 * π) :
    ∃ δ : Real.Angle → ℝ, Continuous δ ∧ a + δ a = 0 ∧ b + δ b = π / 2 ∧ c + δ c = π ∧
      d + δ d = 3 * π / 2 ∧ ∀ θ ∈ Ico a (a + 2 * π),
        (Real.cos (θ + δ θ) = 0 → θ = b ∨ θ = d) ∧ (Real.sin (θ + δ θ) = 0 → θ = a ∨ θ = c) ∧
        (θ ∈ Ioo a b → θ + δ θ ∈ Ioo 0 (π / 2)) ∧ (θ ∈ Ioo b c → θ + δ θ ∈ Ioo (π / 2) π) ∧
        (θ ∈ Ioo c d → θ + δ θ ∈ Ioo π (3 * π / 2)) ∧
        (θ ∈ Ioo d (a + 2 * π) → θ + δ θ ∈ Ioo (3 * π / 2) (2 * π)) := by
  set e := a + 2 * π with he
  set f : ℝ → ℝ := fun θ => π / 2 * (ramp a b θ + ramp b c θ + ramp c d θ + ramp d e θ)
  have h0 : ∀ {x y θ : ℝ}, x < y → θ ≤ x → ramp x y θ = 0 := fun {x y θ} h h' =>
    max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have h1 : ∀ {x y θ : ℝ}, x < y → y ≤ θ → ramp x y θ = 1 := fun {x y θ} h h' => by
    rw [ramp, min_eq_left ((one_le_div (by linarith)).2 (by linarith)), max_eq_right zero_le_one]
  have hm : ∀ {x y θ : ℝ}, θ ∈ Ioo x y → ramp x y θ ∈ Ioo (0 : ℝ) 1 := fun {x y θ} h => by
    have hp : 0 < (θ - x) / (y - x) := div_pos (by linarith [h.1]) (by linarith [h.1, h.2])
    have hl : (θ - x) / (y - x) < 1 := by
      rw [div_lt_one (by linarith [h.1, h.2])]; linarith [h.2]
    rw [ramp, min_eq_right hl.le, max_eq_right hp.le]
    exact ⟨hp, hl⟩
  set g : ℝ → ℝ := fun θ => f θ - θ
  have hfa : f a = 0 := by simp [f, h0 hab le_rfl, h0 hbc hab.le, h0 hcd (hab.trans hbc).le,
    h0 hda ((hab.trans hbc).trans hcd).le]
  have hfb : f b = π / 2 := by simp [f, h1 hab le_rfl, h0 hbc le_rfl, h0 hcd hbc.le,
    h0 hda (hbc.trans hcd).le]
  have hfc : f c = π := by
    simp [f, h1 hab hbc.le, h1 hbc le_rfl, h0 hcd le_rfl, h0 hda hcd.le]; ring
  have hfd : f d = 3 * π / 2 := by
    simp [f, h1 hab (hbc.trans hcd).le, h1 hbc hcd.le, h1 hcd le_rfl, h0 hda le_rfl]; ring
  have hfe : f e = 2 * π := by
    simp [f, h1 hab ((hbc.trans hcd).trans hda).le, h1 hbc (hcd.trans hda).le, h1 hcd hda.le,
      h1 hda le_rfl]
    ring
  have hper : g a = g (a + 2 * π) := by simp only [g, ← he, hfa, hfe]; simp [he]
  obtain ⟨δ₀, hcont, hval⟩ : ∃ δ₀ : Real.Angle → ℝ, Continuous δ₀ ∧
      ∀ θ ∈ Ico a e, θ + δ₀ θ = f θ := by
    have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
    refine ⟨AddCircle.liftIco (2 * π) a g,
      AddCircle.liftIco_continuous hper (Continuous.continuousOn ?_), fun θ hθ => ?_⟩
    · simp only [g, f, ramp]
      fun_prop
    · refine (congrArg (θ + ·) (AddCircle.liftIco_coe_apply hθ)).trans ?_
      simp [g]
  refine ⟨δ₀, hcont, (hval a ⟨le_rfl, by linarith⟩).trans hfa,
    (hval b ⟨hab.le, by linarith⟩).trans hfb,
    (hval c ⟨by linarith, by linarith⟩).trans hfc, (hval d ⟨by linarith, hda⟩).trans hfd,
    fun θ hθ => ?_⟩
  rw [hval θ hθ]
  have i1 : θ ∈ Ioo a b → f θ ∈ Ioo 0 (π / 2) := fun h => by
    have := hm h
    simp only [f, h0 hbc h.2.le, h0 hcd (h.2.trans hbc).le,
      h0 hda (h.2.trans (hbc.trans hcd)).le, add_zero]
    exact ⟨by nlinarith [this.1, Real.pi_pos], by nlinarith [this.2, Real.pi_pos]⟩
  have i2 : θ ∈ Ioo b c → f θ ∈ Ioo (π / 2) π := fun h => by
    have := hm h
    simp only [f, h1 hab h.1.le, h0 hcd h.2.le, h0 hda (h.2.trans hcd).le, add_zero]
    exact ⟨by nlinarith [this.1, Real.pi_pos], by nlinarith [this.2, Real.pi_pos]⟩
  have i3 : θ ∈ Ioo c d → f θ ∈ Ioo π (3 * π / 2) := fun h => by
    have := hm h
    simp only [f, h1 hab (hbc.trans h.1).le, h1 hbc h.1.le, h0 hda h.2.le, add_zero]
    exact ⟨by nlinarith [this.1, Real.pi_pos], by nlinarith [this.2, Real.pi_pos]⟩
  have i4 : θ ∈ Ioo d e → f θ ∈ Ioo (3 * π / 2) (2 * π) := fun h => by
    have := hm h
    simp only [f, h1 hab ((hbc.trans hcd).trans h.1).le, h1 hbc (hcd.trans h.1).le, h1 hcd h.1.le]
    exact ⟨by nlinarith [this.1, Real.pi_pos], by nlinarith [this.2, Real.pi_pos]⟩
  have hcases : θ = a ∨ θ ∈ Ioo a b ∨ θ = b ∨ θ ∈ Ioo b c ∨ θ = c ∨ θ ∈ Ioo c d ∨ θ = d ∨
      θ ∈ Ioo d e := by
    rcases hθ.1.eq_or_lt with h | h
    · exact .inl h.symm
    rcases lt_trichotomy θ b with h' | h' | h'
    · exact .inr (.inl ⟨h, h'⟩)
    · exact .inr (.inr (.inl h'))
    rcases lt_trichotomy θ c with h'' | h'' | h''
    · exact .inr (.inr (.inr (.inl ⟨h', h''⟩)))
    · exact .inr (.inr (.inr (.inr (.inl h''))))
    rcases lt_trichotomy θ d with h₃ | h₃ | h₃
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h'', h₃⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h₃))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h₃, hθ.2⟩))))))
  refine ⟨fun h => ?_, fun h => ?_, i1, i2, i3, i4⟩
  · rcases hcases with rfl | h' | h' | h' | rfl | h' | h' | h'
    · rw [hfa] at h; simp at h
    · exact absurd h (Real.cos_pos_of_mem_Ioo ⟨by linarith [(i1 h').1, Real.pi_pos],
        (i1 h').2⟩).ne'
    · exact .inl h'
    · exact absurd h (Real.cos_neg_of_pi_div_two_lt_of_lt (i2 h').1
        (by linarith [(i2 h').2, Real.pi_pos])).ne
    · rw [hfc] at h; simp at h
    · exact absurd h (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [(i3 h').1, Real.pi_pos])
        (by linarith [(i3 h').2])).ne
    · exact .inr h'
    · rw [← Real.cos_sub_two_pi] at h
      exact absurd h (Real.cos_pos_of_mem_Ioo ⟨by linarith [(i4 h').1],
        by linarith [(i4 h').2, Real.pi_pos]⟩).ne'
  · rcases hcases with h' | h' | rfl | h' | h' | h' | rfl | h'
    · exact .inl h'
    · exact absurd h (Real.sin_pos_of_pos_of_lt_pi (i1 h').1
        (by linarith [(i1 h').2, Real.pi_pos])).ne'
    · rw [hfb] at h; simp at h
    · exact absurd h (Real.sin_pos_of_pos_of_lt_pi (by linarith [(i2 h').1, Real.pi_pos])
        (i2 h').2).ne'
    · exact .inr h'
    · rw [← Real.sin_sub_two_pi] at h
      exact absurd h (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [(i3 h').2, Real.pi_pos])
        (by linarith [(i3 h').1])).ne
    · rw [hfd, ← Real.sin_sub_two_pi, show 3 * π / 2 - 2 * π = -(π / 2) by ring] at h
      simp at h
    · rw [← Real.sin_sub_two_pi] at h
      exact absurd h (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [(i4 h').2])
        (by linarith [(i4 h').1, Real.pi_pos])).ne

/-- Along a half of the disc a coordinate keeps its sign. -/
theorem pos_mul_of_halfDisc {T : ℂ → ℝ} {L : ℂ →L[ℝ] ℝ} {ρ : ℝ}
    (hT : ContinuousOn T (ball 0 ρ)) (h0 : ∀ z ∈ ball (0 : ℂ) ρ, L z ≠ 0 → T z ≠ 0) {v : ℂ}
    (hv : v ∈ ball (0 : ℂ) ρ) (hsv : 0 < L v) (hTv : 0 < T v) {v' : ℂ}
    (hv' : v' ∈ ball (0 : ℂ) ρ) (hsv' : L v' < 0) (hTv' : T v' < 0) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) ρ) (hLz : L z ≠ 0) : 0 < L z * T z := by
  rcases lt_or_gt_of_ne hLz with h | h
  · have hS := ((convex_ball (0 : ℂ) ρ).inter
      (convex_halfSpace_lt L.toLinearMap.isLinear 0)).isPreconnected
    have := FloerAnalysis.CornerChart.mul_pos_of_isPreconnected hS (hT.mono inter_subset_left)
      (fun w hw => h0 w hw.1 (ne_of_lt hw.2)) (z := z) ⟨hz, h⟩ (w := v') ⟨hv', hsv'⟩
    nlinarith
  · have hS := ((convex_ball (0 : ℂ) ρ).inter
      (convex_halfSpace_gt L.toLinearMap.isLinear 0)).isPreconnected
    have := FloerAnalysis.CornerChart.mul_pos_of_isPreconnected hS (hT.mono inter_subset_left)
      (fun w hw => h0 w hw.1 (ne_of_gt hw.2)) (z := z) ⟨hz, h⟩ (w := v) ⟨hv, hsv⟩
    exact mul_pos h (by nlinarith)

/-- **Rays in their order.**  A map of a disc that fixes the centre only, sends the four half
axes into rays at angles in cyclic order and nothing off an axis into its two rays preserves
orientation at the centre, and sends the quarters between the rays. -/
theorem isOrientationPreservingAt_of_rays {T : ℂ → ℂ} {ρ a b c d : ℝ} (hρ : 0 < ρ) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hda : d < a + 2 * π) (hT : ContinuousOn T (ball 0 ρ))
    (hT0 : T 0 = 0) (hne : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → T z ≠ 0)
    (hray : ∀ r ∈ Ioo (0 : ℝ) ρ, T r = (((‖T r‖ : ℝ) : ℂ) * Complex.exp (((a : ℝ) : ℂ) * Complex.I))
        ∧
      T (r * Complex.I) = (((‖T (r * Complex.I)‖ : ℝ) : ℂ) * Complex.exp
          (((b : ℝ) : ℂ) * Complex.I)) ∧
      T (-r) = (((‖T (-r)‖ : ℝ) : ℂ) * Complex.exp (((c : ℝ) : ℂ) * Complex.I)) ∧
      T (-(r * Complex.I)) = (((‖T (-(r * Complex.I))‖ : ℝ) : ℂ) * Complex.exp
          (((d : ℝ) : ℂ) * Complex.I)))
    (hre : ∀ z ∈ ball (0 : ℂ) ρ, T z = (((‖T z‖ : ℝ) : ℂ) * Complex.exp (((b : ℝ) : ℂ) * Complex.I))
        ∨ T z = (((‖T z‖ : ℝ) : ℂ) * Complex.exp (((d : ℝ) : ℂ) * Complex.I)) → z.re = 0)
    (him : ∀ z ∈ ball (0 : ℂ) ρ,
      T z = (((‖T z‖ : ℝ) : ℂ) * Complex.exp (((a : ℝ) : ℂ) * Complex.I)) ∨ T z =
          (((‖T z‖ : ℝ) : ℂ) * Complex.exp (((c : ℝ) : ℂ) * Complex.I)) → z.im = 0) :
    IsOrientationPreservingAt T 0 ∧ ∀ z ∈ ball (0 : ℂ) ρ, z.re ≠ 0 → z.im ≠ 0 →
      ∃ θ, T z = (((‖T z‖ : ℝ) : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) ∧
          (0 < z.re → 0 < z.im → θ ∈ Ioo a b) ∧
        (z.re < 0 → 0 < z.im → θ ∈ Ioo b c) ∧ (z.re < 0 → z.im < 0 → θ ∈ Ioo c d) ∧
        (0 < z.re → z.im < 0 → θ ∈ Ioo d (a + 2 * π)) := by
  obtain ⟨δ, hδ, ea, eb, ec, ed, hδ'⟩ := exists_angleShift hab hbc hcd hda
  set G := fun z => turnBy δ (T z)
  have hG : ContinuousOn G (ball 0 ρ) := (continuous_turnBy hδ).comp_continuousOn hT
  have hpolar : ∀ w : ℂ, w ≠ 0 → ∃ θ ∈ Ico a (a + 2 * π), w = (((‖w‖ : ℝ) : ℂ) * Complex.exp
      (((θ : ℝ) : ℂ) * Complex.I)) := fun w _ => by
    refine ⟨toIcoMod Real.two_pi_pos a (Complex.arg w), toIcoMod_mem_Ico _ _ _, ?_⟩
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨toIcoDiv Real.two_pi_pos a (Complex.arg w), ?_⟩
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  have hGre : ∀ z ∈ ball (0 : ℂ) ρ, Complex.reCLM z ≠ 0 → Complex.reCLM (G z) ≠ 0 := by
    intro z hz hz0 h
    have hw : T z ≠ 0 := hne z hz fun e => hz0 (by simp [e])
    obtain ⟨θ, hθ, e⟩ := hpolar _ hw
    simp only [G, Complex.reCLM_apply] at h
    rw [e, turnBy_polar (norm_pos_iff.2 hw)] at h
    simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_eq_zero, norm_eq_zero, hw, false_or] at h
    exact hz0 (hre z hz (((hδ' θ hθ).1 h).imp (fun (e' : θ = b) => e' ▸ e)
      fun (e' : θ = d) => e' ▸ e))
  have hGim : ∀ z ∈ ball (0 : ℂ) ρ, Complex.imCLM z ≠ 0 → Complex.imCLM (G z) ≠ 0 := by
    intro z hz hz0 h
    have hw : T z ≠ 0 := hne z hz fun e => hz0 (by simp [e])
    obtain ⟨θ, hθ, e⟩ := hpolar _ hw
    simp only [G, Complex.imCLM_apply] at h
    rw [e, turnBy_polar (norm_pos_iff.2 hw)] at h
    simp only [Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, mul_eq_zero, norm_eq_zero, hw, false_or] at h
    exact hz0 (him z hz (((hδ' θ hθ).2.1 h).imp (fun (e' : θ = a) => e' ▸ e)
      fun (e' : θ = c) => e' ▸ e))
  -- the four points on the half axes
  have hr : ρ / 2 ∈ Ioo 0 ρ := ⟨by linarith, by linarith⟩
  obtain ⟨r1, r2, r3, r4⟩ := hray _ hr
  have hb : ∀ v : ℂ, ‖v‖ = 1 → ((ρ / 2 : ℝ) : ℂ) * v ∈ ball (0 : ℂ) ρ := fun v hv => by
    rw [mem_ball_zero_iff, norm_mul, hv, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hp : ((ρ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by simpa using hb 1 (by simp)
  have hi := hb Complex.I Complex.norm_I
  have hn : -((ρ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ := by simpa using hb (-1) (by simp)
  have hni : -(((ρ / 2 : ℝ) : ℂ) * Complex.I) ∈ ball (0 : ℂ) ρ := by
    simpa using hb (-Complex.I) (by simp)
  have hval : ∀ z ∈ ball (0 : ℂ) ρ, z ≠ 0 → ∀ θ, T z = (((‖T z‖ : ℝ) : ℂ) * Complex.exp
      (((θ : ℝ) : ℂ) * Complex.I)) →
      G z = (((‖T z‖ : ℝ) : ℂ) * Complex.exp (((θ + δ θ : ℝ) : ℂ) * Complex.I)) := fun z hz hz0 θ e
          =>
    (congrArg (turnBy δ) e).trans (turnBy_polar (norm_pos_iff.2 (hne z hz hz0)))
  have hr0 : ((ρ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.1.ne'
  have hsre : ∀ z ∈ ball (0 : ℂ) ρ, z.re ≠ 0 → 0 < z.re * (G z).re := fun z hz hz0 => by
    refine pos_mul_of_halfDisc (L := Complex.reCLM) (Complex.continuous_re.comp_continuousOn hG)
      hGre hp (by simp [hr.1]) ?_ hn (by simp [hr.1]) ?_ hz hz0
    · rw [Function.comp_apply, hval _ hp hr0 a r1, ea]
      simpa using hne _ hp hr0
    · rw [Function.comp_apply, hval _ hn (neg_ne_zero.2 hr0) c r3, ec]
      simpa [Complex.exp_pi_mul_I] using hne _ hn (neg_ne_zero.2 hr0)
  have hsim : ∀ z ∈ ball (0 : ℂ) ρ, z.im ≠ 0 → 0 < z.im * (G z).im := fun z hz hz0 => by
    refine pos_mul_of_halfDisc (L := Complex.imCLM) (Complex.continuous_im.comp_continuousOn hG)
      hGim hi (by simp [hr.1]) ?_ hni (by simp [hr.1]) ?_ hz hz0
    · have h0 : ((ρ / 2 : ℝ) : ℂ) * Complex.I ≠ 0 := mul_ne_zero hr0 Complex.I_ne_zero
      rw [Function.comp_apply, hval _ hi h0 b r2, eb]
      simpa [Complex.exp_ofReal_mul_I_im] using hne _ hi h0
    · have h0 : -(((ρ / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 :=
        neg_ne_zero.2 (mul_ne_zero hr0 Complex.I_ne_zero)
      rw [Function.comp_apply, hval _ hni h0 d r4, ed, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im, ← Real.sin_sub_two_pi,
        show 3 * π / 2 - 2 * π = -(π / 2) by ring]
      simpa using hne _ hni h0
  refine ⟨?_, fun z hz hzr hzi => ?_⟩
  · refine isOrientationPreservingAt_of_homotopy (hT.continuousAt (ball_mem_nhds 0 hρ)) hρ
      (fun t z => (1 - max (2 * t - 1) 0) • (T z * Complex.exp
        (((min (2 * t) 1 * δ (Complex.arg (T z) : Real.Angle) : ℝ) : ℂ) * Complex.I)) +
        max (2 * t - 1) 0 • z) ?_ ?_ ?_ ?_
    · have hT' : ContinuousOn (fun p : ℝ × ℂ => T p.2) (Icc 0 1 ×ˢ (ball 0 ρ \ {0})) :=
        hT.comp continuousOn_snd fun p hp => hp.2.1
      have harg : ContinuousOn (fun p : ℝ × ℂ => δ (Complex.arg (T p.2) : Real.Angle))
          (Icc 0 1 ×ˢ (ball 0 ρ \ {0})) := fun p hp =>
        ContinuousAt.comp_continuousWithinAt (g := fun w : ℂ => δ (Complex.arg w : Real.Angle))
          (f := fun p : ℝ × ℂ => T p.2)
          (hδ.continuousAt.comp (Complex.continuousAt_arg_coe_angle (hne _ hp.2.1 hp.2.2)))
          (hT' p hp)
      have hc : ContinuousOn (fun p : ℝ × ℂ => ((min (2 * p.1) 1 *
          δ (Complex.arg (T p.2) : Real.Angle) : ℝ) : ℂ)) (Icc 0 1 ×ˢ (ball 0 ρ \ {0})) :=
        Complex.continuous_ofReal.comp_continuousOn ((by fun_prop : Continuous
          fun p : ℝ × ℂ => min (2 * p.1) 1).continuousOn.mul harg)
      exact ((by fun_prop : Continuous fun p : ℝ × ℂ => 1 - max (2 * p.1 - 1) 0).continuousOn.smul
        (hT'.mul (hc.mul continuousOn_const).cexp)).add
        ((by fun_prop : Continuous fun p : ℝ × ℂ => max (2 * p.1 - 1) 0 • p.2).continuousOn)
    · intro z _
      simp [hT0]
    · intro z _
      norm_num
    · intro t ht z hz
      have hz0 : z ≠ 0 := hz.2
      rcases le_total t (1 / 2) with h | h
      · rw [max_eq_right (by linarith)]
        simpa using hne z hz.1 hz0
      · rw [min_eq_right (by linarith), max_eq_left (by linarith), one_mul]
        show (1 - (2 * t - 1)) • G z + (2 * t - 1) • z ≠ 0
        intro e
        have e1 := congrArg Complex.re e
        have e2 := congrArg Complex.im e
        simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
          Complex.zero_re, Complex.zero_im] at e1 e2
        have key : ∀ x y : ℝ, 0 < x * y → (1 - (2 * t - 1)) * y + (2 * t - 1) * x ≠ 0 := by
          intro x y hxy e
          rcases mul_pos_iff.1 hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
            rcases (show 2 * t - 1 ≤ 1 by linarith [ht.2]).eq_or_lt with h1 | h1 <;>
            nlinarith [mul_nonneg (show 0 ≤ 2 * t - 1 by linarith) (abs_nonneg x)]
        by_cases hzr : z.re = 0
        · have hzi : z.im ≠ 0 := fun h' => hz0 (Complex.ext hzr h')
          exact key _ _ (hsim z hz.1 hzi) e2
        · exact key _ _ (hsre z hz.1 hzr) e1
  · have hw : T z ≠ 0 := hne z hz fun e => hzr (by simp [e])
    obtain ⟨θ, hθ, e⟩ := hpolar _ hw
    have h1 := hsre z hz hzr
    have h2 := hsim z hz hzi
    rw [hval z hz (fun e => hzr (by simp [e])) θ e, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re] at h1
    rw [hval z hz (fun e => hzr (by simp [e])) θ e, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im] at h2
    have hN := norm_pos_iff.2 hw
    obtain ⟨-, -, i1, i2, i3, i4⟩ := hδ' θ hθ
    have hcases : θ = a ∨ θ = b ∨ θ = c ∨ θ = d ∨ θ ∈ Ioo a b ∨ θ ∈ Ioo b c ∨ θ ∈ Ioo c d ∨
        θ ∈ Ioo d (a + 2 * π) := by
      obtain ⟨ha', he'⟩ := hθ
      grind
    refine ⟨θ, e, ?_⟩
    rcases hcases with rfl | rfl | rfl | rfl | h | h | h | h
    · exact absurd (him z hz (.inl e)) hzi
    · exact absurd (hre z hz (.inl e)) hzr
    · exact absurd (him z hz (.inr e)) hzi
    · exact absurd (hre z hz (.inr e)) hzr
    · have hcos := Real.cos_pos_of_mem_Ioo
        (show θ + δ θ ∈ Ioo (-(π / 2)) (π / 2) from ⟨by linarith [(i1 h).1, Real.pi_pos], (i1 h).2⟩)
      have hsin := Real.sin_pos_of_pos_of_lt_pi (i1 h).1 (by linarith [(i1 h).2, Real.pi_pos])
      have : 0 < z.re := by nlinarith [mul_pos hN hcos]
      have : 0 < z.im := by nlinarith [mul_pos hN hsin]
      exact ⟨fun _ _ => h, by intros; linarith, by intros; linarith, by intros; linarith⟩
    · have hcos := Real.cos_neg_of_pi_div_two_lt_of_lt (i2 h).1
        (show θ + δ θ < π + π / 2 by linarith [(i2 h).2, Real.pi_pos])
      have hsin := Real.sin_pos_of_pos_of_lt_pi (by linarith [(i2 h).1, Real.pi_pos]) (i2 h).2
      have : z.re < 0 := by nlinarith [mul_neg_of_pos_of_neg hN hcos]
      have : 0 < z.im := by nlinarith [mul_pos hN hsin]
      exact ⟨by intros; linarith, fun _ _ => h, by intros; linarith, by intros; linarith⟩
    · have hcos := Real.cos_neg_of_pi_div_two_lt_of_lt
        (show π / 2 < θ + δ θ by linarith [(i3 h).1, Real.pi_pos])
        (show θ + δ θ < π + π / 2 by linarith [(i3 h).2])
      have hsin := Real.sin_neg_of_neg_of_neg_pi_lt
        (show θ + δ θ - 2 * π < 0 by linarith [(i3 h).2, Real.pi_pos])
        (by linarith [(i3 h).1])
      rw [Real.sin_sub_two_pi] at hsin
      have : z.re < 0 := by nlinarith [mul_neg_of_pos_of_neg hN hcos]
      have : z.im < 0 := by nlinarith [mul_neg_of_pos_of_neg hN hsin]
      exact ⟨by intros; linarith, by intros; linarith, fun _ _ => h, by intros; linarith⟩
    · have hcos := Real.cos_pos_of_mem_Ioo
        (show θ + δ θ - 2 * π ∈ Ioo (-(π / 2)) (π / 2) from
          ⟨by linarith [(i4 h).1], by linarith [(i4 h).2, Real.pi_pos]⟩)
      have hsin := Real.sin_neg_of_neg_of_neg_pi_lt
        (show θ + δ θ - 2 * π < 0 by linarith [(i4 h).2])
        (by linarith [(i4 h).1, Real.pi_pos])
      rw [Real.cos_sub_two_pi] at hcos
      rw [Real.sin_sub_two_pi] at hsin
      have : 0 < z.re := by nlinarith [mul_pos hN hcos]
      have : z.im < 0 := by nlinarith [mul_neg_of_pos_of_neg hN hsin]
      exact ⟨by intros; linarith, by intros; linarith, by intros; linarith, fun _ _ => h⟩

end FloerTheory.BorderedUniqueness

end
