/-
Germs of homeomorphisms of the plane that fix the real line.
-/
import Canon.Lemmas.Jordan.LineGerm
import Canon.Lemmas.MarkedSurface.CrossChartChange
import Canon.Lemmas.MarkedSurface.DiskTangle.BigonModel

/-!
# Extending a germ that fixes the real line

An injective continuous map of a disc about the origin that fixes the real diameter keeps the two
half discs on their sides or exchanges them.  Up to complex conjugation it therefore extends, near
the origin, to a homeomorphism of the plane which fixes the real line and all points off a given
disc.

## Main results

* `Jordan.exists_homeomorph_extend_fixedLine`.
-/

open Set Filter Metric Topology
open scoped ComplexConjugate

namespace Jordan

/-- **A homeomorphism that preserves the real line is made to fix it.**  If it moves no real point
near the origin and no point off a disc, it changes neither there. -/
theorem exists_homeomorph_fixedLine {Φ : ℂ ≃ₜ ℂ} {R : ℝ} (hR : 0 < R)
    (h1 : ∀ z, R ≤ ‖z‖ → Φ z = z) (h2 : ∀ z, (Φ z).im = 0 ↔ z.im = 0)
    (h0 : ∀ᶠ x : ℝ in 𝓝 0, Φ x = x) :
    ∃ Ψ : ℂ ≃ₜ ℂ, Ψ =ᶠ[𝓝 0] Φ ∧ (∀ z, 2 * R ≤ ‖z‖ → Ψ z = z) ∧ ∀ x : ℝ, Ψ x = x := by
  have h2' : ∀ x : ℝ, (Φ.symm x).im = 0 := fun x => (h2 _).1 (by simp)
  have hre : ∀ x : ℝ, ((Φ.symm x).re : ℂ) = Φ.symm x := fun x =>
    Complex.ext rfl (by simp [h2' x])
  set ψ : ℝ → ℝ := fun x => (Φ.symm x).re with hψ
  have hψc : Continuous ψ := by fun_prop
  have hψi : Function.Injective ψ := fun x y h => Complex.ofReal_injective (Φ.symm.injective
    ((hre x).symm.trans ((congrArg Complex.ofReal h).trans (hre y))))
  have hψR : ∀ x : ℝ, R ≤ |x| → ψ x = x := fun x hx => by
    have : Φ.symm x = x := Φ.symm_apply_eq.2 (h1 x (by simpa using hx)).symm
    simp [hψ, this]
  have hψm : StrictMono ψ := by
    refine (hψc.strictMono_of_inj hψi).resolve_right fun h => ?_
    have := h (show -R < R by linarith)
    rw [hψR R (by simp [abs_of_pos hR]), hψR (-R) (by simp [abs_of_pos hR])] at this
    linarith
  -- the map of the line dies out with the height
  have hl : ∀ y : ℝ, 0 ≤ min 1 (|y| / R) ∧ min 1 (|y| / R) ≤ 1 := fun y =>
    ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  obtain ⟨k, hk⟩ := MarkedSurface.exists_homeomorph_of_strictMono_re
    (φ := fun y x => ψ x + min 1 (|y| / R) * (x - ψ x)) (r := R) (by fun_prop)
    (fun y x x' hx => by
      have := hψm hx
      obtain ⟨h0, h1⟩ := hl y
      show ψ x + min 1 (|y| / R) * (x - ψ x) < ψ x' + min 1 (|y| / R) * (x' - ψ x')
      rcases h1.lt_or_eq with h | h
      · nlinarith
      · rw [h]
        linarith)
    fun y x hx => by simp [hψR x hx]
  refine ⟨k.trans Φ, ?_, fun z hz => ?_, fun x => ?_⟩
  · have h0' : ∀ᶠ x : ℝ in 𝓝 0, ψ x = x := h0.mono fun x hx => by
      have : Φ.symm x = x := Φ.symm_apply_eq.2 hx.symm
      simp [hψ, this]
    filter_upwards [(Complex.continuous_re.tendsto' 0 0 rfl).eventually h0'] with z hz
    show Φ (k z) = Φ z
    rw [hk, hz]
    simp
  · have hkz : k z = z := by
      rw [hk]
      refine Complex.ext ?_ rfl
      by_cases hx : R ≤ |z.re|
      · simp [hψR _ hx]
      · have hy : R ≤ |z.im| := by
          by_contra hy
          have := Complex.norm_le_abs_re_add_abs_im z
          linarith
        have : min 1 (|z.im| / R) = 1 := min_eq_left ((one_le_div hR).2 hy)
        simp [this]
    show Φ (k z) = z
    rw [hkz, h1 z (by linarith)]
  · have : k x = Φ.symm x := by
      rw [hk, ← hre]
      exact Complex.ext (by simp [hψ]) (by simp)
    show Φ (k x) = x
    rw [this, Φ.apply_symm_apply]

/-- **A germ that fixes the real line extends.**  An injective continuous map of a disc about the
origin that fixes the real diameter agrees near the origin, up to complex conjugation, with a
homeomorphism of the plane which fixes all real points and all points off a given disc. -/
theorem exists_homeomorph_extend_fixedLine {G : ℂ → ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hG : ContinuousOn G (ball 0 ρ)) (hi : InjOn G (ball 0 ρ))
    (hline : ∀ x : ℝ, |x| < ρ → G x = x) :
    ∃ Φ : ℂ ≃ₜ ℂ, (Φ =ᶠ[𝓝 0] G ∨ Φ =ᶠ[𝓝 0] fun z => G (conj z)) ∧ (∀ z, R ≤ ‖z‖ → Φ z = z) ∧
      ∀ x : ℝ, Φ x = x := by
  have hG0 : G 0 = 0 := by simpa using hline 0 (by simpa)
  -- a smaller disc with small image
  obtain ⟨r, hr, hrR, hrρ, hrG⟩ : ∃ r > 0, r < R / 2 ∧ r < ρ ∧
      ∀ z ∈ closedBall (0 : ℂ) r, G z ∈ ball (0 : ℂ) (min ρ (R / 2)) := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1
      ((hG.continuousAt (ball_mem_nhds 0 hρ)).preimage_mem_nhds
        (by rw [hG0]; exact ball_mem_nhds 0 (lt_min hρ (half_pos hR)) :
          ball (0 : ℂ) (min ρ (R / 2)) ∈ 𝓝 (G 0)))
    have h3 : 0 < min ε (min ρ (R / 2)) := lt_min hε (lt_min hρ (half_pos hR))
    refine ⟨min ε (min ρ (R / 2)) / 2, half_pos h3, ?_, ?_, fun z hz => h ?_⟩
    · exact (half_lt_self h3).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    · exact (half_lt_self h3).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact closedBall_subset_ball ((half_lt_self h3).trans_le (min_le_left _ _)) hz
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 ρ := closedBall_subset_ball hrρ
  have him : ∀ z ∈ closedBall (0 : ℂ) r, (G z).im = 0 → z.im = 0 := fun z hz h => by
    have hGz : G z = ((G z).re : ℂ) := Complex.ext (by simp) (by simp [h])
    have hlt : |(G z).re| < ρ := (Complex.abs_re_le_norm _).trans_lt
      ((mem_ball_zero_iff.1 (hrG z hz)).trans_le (min_le_left _ _))
    have := hi (hsub hz) (show ((G z).re : ℂ) ∈ ball (0 : ℂ) ρ by simpa using hlt)
      (by rw [hline _ hlt, ← hGz])
    rw [this]
    simp
  have hGr : ContinuousOn G (closedBall 0 r) := hG.mono hsub
  have hir : InjOn G (closedBall 0 r) := hi.mono hsub
  have hfix : ∀ x : ℝ, |x| ≤ r → G x = x := fun x hx => hline x (hx.trans_lt hrρ)
  have hmaps : MapsTo G (closedBall 0 r) (ball 0 (R / 2)) := fun z hz =>
    ball_subset_ball (min_le_right _ _) (hrG z hz)
  -- a map that keeps the sides extends
  have key : ∀ K : ℂ → ℂ, ContinuousOn K (closedBall 0 r) → InjOn K (closedBall 0 r) →
      (∀ x : ℝ, |x| ≤ r → K x = x) → MapsTo K (closedBall 0 r) (ball 0 (R / 2)) →
      (∀ z ∈ closedBall (0 : ℂ) r, 0 < z.im → 0 < (K z).im) →
      (∀ z ∈ closedBall (0 : ℂ) r, z.im < 0 → (K z).im < 0) →
      ∃ Φ : ℂ ≃ₜ ℂ, Φ =ᶠ[𝓝 0] K ∧ (∀ z, R ≤ ‖z‖ → Φ z = z) ∧ ∀ x : ℝ, Φ x = x := by
    intro K hK hKi hKx hKR hKu hKd
    obtain ⟨Φ, hΦ, hΦR, hΦi⟩ := exists_homeomorph_extend_lineGerm hr hrR hK hKi hKu hKd
      (fun z hz h => by
        have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
        have hn := mem_closedBall_zero_iff.1 hz
        rw [hzr, hKx _ ((Complex.abs_re_le_norm z).trans hn)]
        simp)
      hKR (by
        rw [hKx _ (by rw [abs_neg, abs_of_pos hr]), hKx _ (abs_of_pos hr).le]
        simpa using hr)
    have hΦK : Φ =ᶠ[𝓝 0] K := eventually_of_mem (closedBall_mem_nhds 0 hr) hΦ
    obtain ⟨Ψ, h1, h2, h3⟩ := exists_homeomorph_fixedLine (half_pos hR) hΦR hΦi (by
      filter_upwards [closedBall_mem_nhds (0 : ℝ) hr] with x hx
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx
      rw [hΦ (by simpa using hx), hKx x hx])
    exact ⟨Ψ, h1.trans hΦK, fun z hz => h2 z (by linarith), h3⟩
  -- each half disc stays on one side
  have hside : ∀ c : ℝ, c ≠ 0 → |c| ≤ r → ∀ z ∈ closedBall (0 : ℂ) r, 0 < c * z.im →
      0 < (G ⟨0, c⟩).im * (G z).im := fun c hc hcr z hz hcz => by
    have hm : (⟨0, c⟩ : ℂ) ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simpa using hcr
    have hcon : Convex ℝ (closedBall (0 : ℂ) r ∩ {z | 0 < c * z.im}) :=
      (convex_closedBall 0 r).inter (convex_halfSpace_gt (f := fun z : ℂ => c * z.im)
        ⟨fun x y => by simp [mul_add], fun a x => by simp [mul_left_comm]⟩ 0)
    have h0 : ∀ w ∈ closedBall (0 : ℂ) r ∩ {z | 0 < c * z.im}, (G w).im ≠ 0 := fun w hw h => by
      have := hw.2
      rw [mem_ofPred_eq, him w hw.1 h, mul_zero] at this
      exact this.false
    have hmU : (⟨0, c⟩ : ℂ) ∈ closedBall (0 : ℂ) r ∩ {z | 0 < c * z.im} :=
      ⟨hm, mul_self_pos.2 hc⟩
    exact MarkedSurface.pos_of_isPreconnected_of_ne_zero hcon.isPreconnected
      (f := fun w => (G ⟨0, c⟩).im * (G w).im)
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
        (hGr.mono inter_subset_left))) (fun w hw => mul_ne_zero (h0 _ hmU) (h0 w hw)) hmU
      ⟨hz, hcz⟩ (mul_self_pos.2 (h0 _ hmU))
  have hup := hside r hr.ne' (abs_of_pos hr).le
  have hdown := hside (-r) (neg_ne_zero.2 hr.ne') (by rw [abs_neg, abs_of_pos hr])
  set a : ℝ := (G ⟨0, r⟩).im
  set b : ℝ := (G ⟨0, -r⟩).im
  have ha : a ≠ 0 := fun h => by
    have := hup ⟨0, r⟩ (by
      rw [mem_closedBall_zero_iff]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by simp [abs_of_pos hr]))
      (mul_self_pos.2 hr.ne')
    simp [h] at this
  -- the two sides are not the same, since the image is a neighbourhood of the origin
  have hab : a * b < 0 := by
    by_contra hab
    have hle : ∀ z ∈ closedBall (0 : ℂ) r, 0 ≤ a * (G z).im := fun z hz => by
      rcases lt_trichotomy z.im 0 with h | h | h
      · have h1 := hdown z hz (by nlinarith)
        by_contra h2
        nlinarith [mul_pos_of_neg_of_neg (not_le.1 h2) (neg_lt_zero.2 h1), sq_nonneg (G z).im]
      · have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
        have hn := mem_closedBall_zero_iff.1 hz
        rw [hzr, hfix _ ((Complex.abs_re_le_norm z).trans hn)]
        simp
      · exact (hup z hz (mul_pos hr h)).le
    have ho : G '' ball 0 r ∈ 𝓝 (0 : ℂ) :=
      (Complex.isOpen_image_of_continuousOn_of_injOn isOpen_ball
        (hGr.mono ball_subset_closedBall) (hir.mono ball_subset_closedBall)).mem_nhds
        ⟨0, mem_ball_self hr, hG0⟩
    have ht : Tendsto (fun t : ℝ => ((-a * t : ℝ) : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun t : ℝ => ((-a * t : ℝ) : ℂ) * Complex.I).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨z, hz, hzt⟩, ht0⟩ := ((ht.eventually ho).and self_mem_nhdsWithin).exists
    have := hle z (ball_subset_closedBall hz)
    rw [hzt, Complex.im_ofReal_mul, Complex.I_im] at this
    have h3 : 0 < a * a * t := mul_pos (mul_self_pos.2 ha) ht0
    nlinarith
  rcases lt_or_gt_of_ne ha with h | h
  · have hb : 0 < b := by
      by_contra hb
      nlinarith
    have hconj : MapsTo (conj : ℂ → ℂ) (closedBall 0 r) (closedBall 0 r) := fun z hz => by
      simpa using hz
    obtain ⟨Φ, h1, h2, h3⟩ := key (fun z => G (conj z))
      (hGr.comp Complex.continuous_conj.continuousOn hconj)
      (fun x hx y hy hxy => (starRingEnd ℂ).injective (hir (hconj hx) (hconj hy) hxy))
      (fun x hx => by simp [hfix x hx]) (hmaps.comp hconj)
      (fun z hz hz0 => (mul_pos_iff_of_pos_left hb).1 (hdown _ (hconj hz) (by
        rw [Complex.conj_im]
        nlinarith)))
      (fun z hz hz0 => by
        have := hup _ (hconj hz) (by
          rw [Complex.conj_im]
          nlinarith)
        by_contra h0
        nlinarith)
    exact ⟨Φ, .inr h1, h2, h3⟩
  · obtain ⟨Φ, h1, h2, h3⟩ := key G hGr hir hfix hmaps
      (fun z hz hz0 => (mul_pos_iff_of_pos_left h).1 (hup z hz (mul_pos hr hz0)))
      (fun z hz hz0 => by
        have := hdown z hz (by nlinarith)
        have hb : b < 0 := by
          by_contra hb
          nlinarith
        by_contra h0
        nlinarith)
    exact ⟨Φ, .inl h1, h2, h3⟩

end Jordan
