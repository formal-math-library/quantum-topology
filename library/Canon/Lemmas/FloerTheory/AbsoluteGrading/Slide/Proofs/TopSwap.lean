/-
A diffeomorphism that exchanges the cores and the slid family of a slide.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Slide.Proofs.CutSwap
import Canon.Lemmas.FloerAnalysis.HS.SlideTopCorners

/-!
# The two families of a slide exchanged

The inversion exchanges the old and the slid circle, half a turn round the point between the
centres exchanges the kept circle and its translate, and in every other band half a turn with a
push exchanges the core and the wave.  Together an orientation preserving diffeomorphism fixes
the basepoints, exchanges the families circle by circle and moves every top corner.

## Main results

* `FloerTheory.AbsoluteGrading.exists_topSwap`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy (IsDiagramFamily IsBand wave)
open FloerAnalysis.Surgery (IsShift bandShift)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- **Half a turn round the middle circle.** -/
theorem exists_keptSwap (hw : range D.w ⊆ K) :
    ∃ τ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ y : ℂ →L[ℝ] ℂ).det) ∧ (∀ j, τ (D.w j) = D.w j) ∧
      (∀ z : ℂ, |‖z - (middleCentre B : ℂ)‖ - middleRadius B| ≤ B.δ / 16 →
        τ (B.chart z) = B.chart (2 * (middleCentre B : ℂ) - z)) ∧
      (∀ z ∈ B.window, (roundForm B.shape.oldLeft B.shape.oldRight z = 0 ∨
        roundForm (cutLeft B) (cutRight B) z = 0) → τ (B.chart z) = B.chart z) ∧
      ∀ y ∉ B.chart '' B.window, τ y = y := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨hδ, o1, o2, o3, o4, o5⟩ := middle_order B
  set m := middleCentre B with hm
  set r := middleRadius B with hr
  have hr8 : 8 * B.δ < r := by rw [hr, middleRadius]; linarith
  have hR : 0 < r := (mul_nonneg (by norm_num) hδ.le).trans_lt hr8
  have hends : m - r = B.shape.keptLeft + B.δ / 16 ∧ m + r = B.shape.keptRight + B.δ / 16 := by
    constructor <;> rw [hm, hr, middleCentre, middleRadius] <;> ring
  have hwin : ∀ θ y : ℝ, |y| ≤ 2 → roundPoint m r B.δ (θ, y) ∈ B.window := fun θ y hy => by
    obtain ⟨u1, u2⟩ := abs_le.1 (abs_roundRadius_sub_le hR hδ hy)
    refine roundPoint_mem (B.range_roundCurve_subset_window ?_ ?_ ?_)
    · linarith
    · exact Or.inl (Or.inr ⟨by linarith [hends.1], by linarith [hends.1]⟩)
    · exact Or.inr ⟨by linarith [hends.2], by linarith [hends.2]⟩
  have hG : IsBand (roundBand B.chart m r B.δ) :=
    isBand_roundBand B.isDisc hR hδ fun θ y hy => B.window_subset (hwin θ y hy)
  set h : ℝ → ℝ := fun t => π * swapCutoff t with hh'
  have hh : IsShift (1 / 2) h :=
    ⟨by norm_num, contDiff_const.mul swapCutoff.contDiff,
      fun t ht => ⟨0, by simp [hh', swapCutoff_eq_zero ht]⟩⟩
  have hfix : ∀ y, (∀ p : ℝ × ℝ, |p.2| < 1 → roundBand B.chart m r B.δ p ≠ y) →
      bandShift (roundBand B.chart m r B.δ) h y = y := fun y hy => Surgery.bandShift_of_notMem h hy
  have hband : ∀ p : ℝ × ℝ, |p.2| < 1 →
      roundBand B.chart m r B.δ p = B.chart (roundPoint m r B.δ p) := fun p hp => by
    rw [roundBand, heightClamp_of_abs_le hp.le]
  refine ⟨hG.shiftDiffeomorph hh, det_mfderiv_bandShift_pos hG hh, fun j => ?_, fun z hz => ?_,
    fun z hzw hz => hfix _ fun p hp he => ?_, fun y hy => hfix y fun p hp he => ?_⟩
  · refine hfix _ fun p hp he => disjoint_left.1 B.disjoint_avoid ?_ (hw (mem_range_self j))
    rw [← he, hband p hp]
    exact mem_image_of_mem _ (hwin p.1 p.2 (hp.le.trans one_le_two))
  · obtain ⟨z1, z2⟩ := abs_le.1 hz
    obtain ⟨θ, y, rfl, hy⟩ := exists_roundPoint_eq (k := m) hR hδ (z := z) fun e => by
      rw [e, sub_self, norm_zero] at z1
      linarith
    set ρ := ‖roundPoint m r B.δ (θ, y) - (m : ℂ)‖
    have hyb : |y| ≤ 1 / 4 := by
      rw [abs_le]
      constructor <;> nlinarith [mul_pos hδ (show 0 < ρ by linarith)]
    have hy1 : |(θ, y).2| < 1 := hyb.trans_lt (by norm_num)
    show bandShift (roundBand B.chart m r B.δ) h (B.chart (roundPoint m r B.δ (θ, y))) = _
    rw [← hband (θ, y) hy1, hG.bandShift_apply h hy1]
    show roundBand B.chart m r B.δ (θ + π * swapCutoff y, y) = _
    rw [swapCutoff_eq_one hyb, mul_one, hband (θ + π, y) hy1]
    congr 1
    simp only [roundPoint, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  · obtain ⟨u1, u2⟩ := abs_le.1 (abs_roundRadius_sub_le hR hδ (y := p.2) (hp.le.trans one_le_two))
    rw [hband p hp] at he
    have hpz := B.isDisc.injOn (B.window_subset (hwin p.1 p.2 (hp.le.trans one_le_two)))
      (B.window_subset hzw) he
    set ρ := roundRadius r B.δ p.2
    have hρ : 0 < ρ := roundRadius_pos hR _
    have hc : roundForm (m - ρ) (m + ρ) z ≤ 0 := by
      rw [← hpz, roundForm_roundPoint]
      refine le_of_eq ?_
      ring
    rcases hz with hz | hz
    · exact (roundForm_pos_of_lt (p := B.shape.oldLeft) (q := B.shape.oldRight)
        ((le_add_of_nonneg_right (mul_nonneg (by norm_num) hδ.le)).trans o2.le)
        (by linarith [hends.1]) (by linarith) hc).ne' hz
    · refine (roundForm_neg_of_nested (p := cutLeft B) (q := cutRight B) ?_ (by linarith) ?_
        hc).ne hz <;> simp only [cutLeft, cutRight] <;> linarith [hends.1, hends.2]
  · exact hy ⟨_, hwin p.1 p.2 (hp.le.trans one_le_two), (hband p hp).symm.trans he⟩

/-- **The other bands exchanged.** -/
theorem exists_wavesSwap (s : Finset (Fin D.d))
    (hs : ∀ l ∈ s, l ≠ B.kept ∧ l ≠ B.slid) :
    ∃ E : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E y : ℂ →L[ℝ] ℂ).det) ∧
      (∀ y, (∀ l ∈ s, ∀ p : ℝ × ℝ, |p.2| < 1 → B.shell l p ≠ y) → E y = y) ∧
      ∀ l ∈ s, (∀ θ, E (B.shell l (θ, 0)) = B.shell l (θ + π, wave (1 / 8, 0) (θ + π))) ∧
        ∀ θ, E (B.shell l (θ, wave (1 / 8, 0) θ)) = B.shell l (θ + π, 0) := by
  classical
  have hv : |((1 / 8 : ℝ), (0 : ℝ)).1| + |((1 / 8 : ℝ), (0 : ℝ)).2| ≤ 1 / 4 := by norm_num
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞, fun y => ?_, fun _ _ => rfl, by simp⟩
    rw [Diffeomorph.coe_refl, mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]
  | insert i s his ih =>
    obtain ⟨E, hdet, hfix, hE⟩ := ih fun l hl => hs l (Finset.mem_insert_of_mem hl)
    obtain ⟨e, hedet, hefix, he0, hew⟩ :=
      exists_bandSwap (B.isBandFamily_shell.isBand i) (v := (1 / 8, 0)) hv
    have hoff : ∀ l ∈ s, ∀ p : ℝ × ℝ, |p.2| < 1 → e (B.shell l p) = B.shell l p :=
      fun l hl p hp => hefix _ fun q hq he => his
        (B.isBandFamily_shell.eq_of_apply_eq i l q p hq hp he ▸ hl)
    have hw8 : ∀ θ, |wave (1 / 8, 0) θ| < 1 := fun θ =>
      (Isotopy.abs_wave_le _ θ).trans_lt (hv.trans_lt (by norm_num))
    refine ⟨E.trans e, fun y => ?_, fun y hy => ?_, fun l hl => ?_⟩
    · rw [Diffeomorph.coe_trans,
        mfderiv_comp y (e.mdifferentiable (by simp) _) (E.mdifferentiable (by simp) _)]
      exact det_comp_pos (hedet _) (hdet y)
    · rw [Diffeomorph.coe_trans, comp_apply, hfix y fun l hl => hy l (Finset.mem_insert_of_mem hl),
        hefix y (hy i (Finset.mem_insert_self i s))]
    · simp only [Diffeomorph.coe_trans, comp_apply]
      rcases Finset.mem_insert.1 hl with rfl | hl
      · have hid : ∀ p : ℝ × ℝ, |p.2| < 1 → E (B.shell l p) = B.shell l p := fun p hp =>
          hfix _ fun l' hl' q hq he =>
            his (B.isBandFamily_shell.eq_of_apply_eq l l' p q hp hq he.symm ▸ hl')
        exact ⟨fun θ => by rw [hid (θ, 0) (by norm_num), he0],
          fun θ => by rw [hid (θ, wave (1 / 8, 0) θ) (hw8 θ), hew]⟩
      · exact ⟨fun θ => by rw [(hE l hl).1, hoff l hl (θ + π, wave (1 / 8, 0) (θ + π)) (hw8 _)],
          fun θ => by rw [(hE l hl).2, hoff l hl (θ + π, 0) (by norm_num)]⟩

/-- **The exchange.**  An orientation preserving diffeomorphism fixes the basepoints, exchanges
the cores and the slid family circle by circle and moves every top corner. -/
theorem exists_topSwap (hk : D.k = 1) (hw : range D.w ⊆ K)
    (hb : IsDiagramFamily D B.coreCurve) {top : Fin D.d → D.Surface}
    (htop : B.IsTopCorners top) :
    ∃ Φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ y : ℂ →L[ℝ] ℂ).det) ∧ (∀ j, Φ (D.w j) = D.w j) ∧
      ∀ l, Φ '' range (B.coreCurve l) = range (B.slidFamily l) ∧
        Φ '' range (B.slidFamily l) = range (B.coreCurve l) ∧ Φ (top l) ≠ top l := by
  classical
  obtain ⟨Φ₁, hdet₁, hw₁, hcut, hann, hthin⟩ := exists_cutSwap B hk hw hb
  obtain ⟨τ, hdetτ, hwτ, hturn, hτcut, hτout⟩ := exists_keptSwap B hw
  set s : Finset (Fin D.d) := Finset.univ.filter fun l => l ≠ B.kept ∧ l ≠ B.slid
  obtain ⟨E, hdetE, hEfix, hE⟩ := exists_wavesSwap B s fun l hl => (Finset.mem_filter.1 hl).2
  set Φ := (Φ₁.trans τ).trans E with hΦ
  have hΦv : ∀ y, Φ y = E (τ (Φ₁ y)) := fun y => rfl
  obtain ⟨hδ, o1, o2, o3, o4, o5⟩ := middle_order B
  obtain ⟨g1, g2, g3⟩ := cut_order B
  obtain ⟨hp1, hp2, hκ, -⟩ := flipPole_spec g1 g2 g3
  obtain ⟨ea, ec, eb, ed⟩ := flipReal_ends g1 g2 g3
  have hEwin : ∀ z ∈ B.window, E (B.chart z) = B.chart z := fun z hz => hEfix _ fun l hl p hp he =>
    B.shell_window l (Finset.mem_filter.1 hl).2.1 (Finset.mem_filter.1 hl).2.2 p hp ⟨z, hz, he.symm⟩
  have h1T : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hcircle : ∀ {l r : ℝ}, l < r → l ∈ B.shape.axis (8 * B.δ) → r ∈ B.shape.axis (8 * B.δ) →
      ∀ z, roundForm l r z = 0 → z ∈ B.window := fun hlr hl hr z hz =>
    B.range_roundCurve_subset_window hlr hl hr ((range_roundCurve hlr).ge hz)
  -- the old and the slid circle
  have hOw : ∀ z, roundForm B.shape.oldLeft B.shape.oldRight z = 0 → z ∈ B.window :=
    hcircle (by linarith) (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
  have hCw : ∀ z, roundForm (cutLeft B) (cutRight B) z = 0 → z ∈ B.window :=
    hcircle (g2.trans g3) (Or.inl (Or.inl ⟨by simp only [cutLeft]; linarith,
      by simp only [cutLeft]; linarith⟩)) (Or.inr ⟨by simp only [cutRight]; linarith,
        by simp only [cutRight]; linarith⟩)
  have hμ : ∀ z, z ≠ (middlePole B : ℂ) →
      (roundForm B.shape.oldLeft B.shape.oldRight z = 0 →
        roundForm (cutLeft B) (cutRight B) (middleFlip B z) = 0) ∧
      (roundForm (cutLeft B) (cutRight B) z = 0 →
        roundForm B.shape.oldLeft B.shape.oldRight (middleFlip B z) = 0) := by
    intro z hz
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' := (roundForm_flipMap_iff hκ (g1.trans hp1) hp2 hz).2.2.2 h
      rwa [ea, eb] at h'
    · have h' := (roundForm_flipMap_iff hκ hp1 (hp2.trans g3) hz).2.2.2 h
      rwa [ec, ed] at h'
  have hslid : ∀ z, (roundForm B.shape.oldLeft B.shape.oldRight z = 0 ∨
      roundForm (cutLeft B) (cutRight B) z = 0) →
      Φ (B.chart z) = B.chart (middleFlip B z) := fun z hz => by
    obtain ⟨hne, hv⟩ := hcut z hz
    have hμz : roundForm B.shape.oldLeft B.shape.oldRight (middleFlip B z) = 0 ∨
        roundForm (cutLeft B) (cutRight B) (middleFlip B z) = 0 :=
      hz.elim (fun h => Or.inr ((hμ z hne).1 h)) fun h => Or.inl ((hμ z hne).2 h)
    have hμw : middleFlip B z ∈ B.window := hμz.elim (hOw _) (hCw _)
    rw [hΦv, hv, hτcut _ hμw hμz, hEwin _ hμw]
  -- the kept circle and its translate
  set m := middleCentre B with hm
  have hkept : ∀ z, (roundForm B.shape.keptLeft B.shape.keptRight z = 0 ∨
      roundForm (B.shape.keptLeft + B.δ / 8) (B.shape.keptRight + B.δ / 8) z = 0) →
      Φ (B.chart z) = B.chart (2 * (m : ℂ) - z) ∧
        (roundForm B.shape.keptLeft B.shape.keptRight z = 0 →
          roundForm (B.shape.keptLeft + B.δ / 8) (B.shape.keptRight + B.δ / 8)
            (2 * (m : ℂ) - z) = 0) ∧
        (roundForm (B.shape.keptLeft + B.δ / 8) (B.shape.keptRight + B.δ / 8) z = 0 →
          roundForm B.shape.keptLeft B.shape.keptRight (2 * (m : ℂ) - z) = 0) := by
    intro z hz
    have hrefl : ∀ u : ℂ, roundForm (B.shape.keptLeft + B.δ / 8) (B.shape.keptRight + B.δ / 8)
        (2 * (m : ℂ) - u) = roundForm B.shape.keptLeft B.shape.keptRight u := fun u => by
      simp only [roundForm_eq, hm, middleCentre, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
      ring
    obtain ⟨k, hk1, hk2, hkw⟩ : ∃ k : ℝ, |k - m| = B.δ / 16 ∧
        ‖z - (k : ℂ)‖ = middleRadius B ∧ z ∈ B.window := by
      rcases hz with hz | hz
      · refine ⟨(B.shape.keptLeft + B.shape.keptRight) / 2, ?_, ?_, hcircle (by linarith)
          (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩) z hz⟩
        · rw [hm, middleCentre, sub_add_cancel_left, abs_neg, abs_of_pos (by linarith)]
        · rw [roundForm_eq_norm, sub_eq_zero] at hz
          exact (pow_left_inj₀ (norm_nonneg _) (by rw [middleRadius]; linarith) two_ne_zero).1 hz
      · refine ⟨(B.shape.keptLeft + B.shape.keptRight) / 2 + B.δ / 8, ?_, ?_, hcircle (by linarith)
          (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩) z hz⟩
        · rw [hm, middleCentre, abs_of_pos (by linarith)]; ring
        · rw [roundForm_eq_norm, sub_eq_zero,
            show (B.shape.keptLeft + B.δ / 8 + (B.shape.keptRight + B.δ / 8)) / 2 =
              (B.shape.keptLeft + B.shape.keptRight) / 2 + B.δ / 8 by ring,
            show B.shape.keptRight + B.δ / 8 - (B.shape.keptLeft + B.δ / 8) =
              B.shape.keptRight - B.shape.keptLeft by ring] at hz
          exact (pow_left_inj₀ (norm_nonneg _) (by rw [middleRadius]; linarith) two_ne_zero).1 hz
    have hnear : |‖z - (m : ℂ)‖ - middleRadius B| ≤ B.δ / 16 := by
      rw [← hk2, ← hk1]
      refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
      rw [show z - (m : ℂ) - (z - (k : ℂ)) = ((k - m : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    refine ⟨?_, fun h => by rw [hrefl]; exact h, fun h => by
      have := hrefl (2 * (m : ℂ) - z); rw [sub_sub_cancel] at this; exact this ▸ h⟩
    have hw2 : (2 * (m : ℂ) - z) ∈ B.window := by
      rcases hz with hz | hz
      · exact hcircle (by linarith) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
          (Or.inr ⟨by linarith, by linarith⟩) _
          ((hrefl z).trans hz : roundForm (B.shape.keptLeft + B.δ / 8) _ _ = 0)
      · have := hrefl (2 * (m : ℂ) - z)
        rw [sub_sub_cancel] at this
        exact hcircle (by linarith) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
          (Or.inr ⟨by linarith, by linarith⟩) _ (this.symm.trans hz)
    rw [hΦv, hann z hnear, hturn z hnear, hEwin _ hw2]
  -- the ranges
  have hcoreR : ∀ (l : Fin D.d), (l = B.slid → range (B.coreCurve l) =
      B.chart '' roundCircle B.shape.oldLeft B.shape.oldRight) ∧ (l = B.kept →
      range (B.coreCurve l) = B.chart '' roundCircle B.shape.keptLeft B.shape.keptRight) := by
    refine fun l => ⟨?_, ?_⟩ <;> rintro rfl <;> rw [B.range_coreCurve]
    · rw [B.shell_slid, range_roundBand_core _ B.shape.old_lt hδ]
    · rw [B.shell_kept, range_roundBand_core _ B.shape.kept_lt hδ]
  have hslidR : ∀ (l : Fin D.d), (l = B.slid → range (B.slidFamily l) =
      B.chart '' roundCircle (cutLeft B) (cutRight B)) ∧ (l = B.kept →
      range (B.slidFamily l) = B.chart '' roundCircle (B.shape.keptLeft + B.δ / 8)
        (B.shape.keptRight + B.δ / 8)) := by
    refine fun l => ⟨?_, ?_⟩ <;> rintro rfl
    · rw [B.slidFamily_eq (Or.inr rfl)]
      simp [SlideBase.movingLeft, SlideBase.movingRight, h1T, B.kept_ne.symm]
    · rw [B.slidFamily_eq (Or.inl rfl)]
      simp [SlideBase.movingLeft, SlideBase.movingRight, h1T]
  have himage : ∀ {A A' : Set ℂ} {F : ℂ → ℂ}, (∀ z ∈ A, Φ (B.chart z) = B.chart (F z) ∧ F z ∈ A') →
      (∀ z ∈ A', F z ∈ A ∧ F (F z) = z) → Φ '' (B.chart '' A) = B.chart '' A' := by
    intro A A' F h h'
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact (h z hz).1 ▸ mem_image_of_mem _ (h z hz).2
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, mem_image_of_mem _ (h' z hz).1, by rw [(h _ (h' z hz).1).1, (h' z hz).2]⟩
  refine ⟨Φ, fun y => ?_, fun j => ?_, fun l => ?_⟩
  · rw [hΦ, Diffeomorph.coe_trans, Diffeomorph.coe_trans,
      mfderiv_comp y (E.mdifferentiable (by simp) _)
        ((τ.mdifferentiable (by simp) _).comp y (Φ₁.mdifferentiable (by simp) _)),
      mfderiv_comp y (τ.mdifferentiable (by simp) _) (Φ₁.mdifferentiable (by simp) _)]
    exact det_comp_pos (hdetE _) (det_comp_pos (hdetτ _) (hdet₁ y))
  · rw [hΦv, hw₁, hwτ]
    exact hEfix _ fun l _ p hp he =>
      B.isBandFamily_shell.notMem l p hp (he ▸ hw (mem_range_self j))
  obtain ⟨hmem, hband, hpants⟩ := htop l
  by_cases hls : l = B.slid
  · obtain ⟨z, hzw, he, him⟩ := hpants (Or.inr hls)
    rw [(hcoreR l).1 hls, (hslidR l).1 hls]
    have hinvol : ∀ u, (roundForm B.shape.oldLeft B.shape.oldRight u = 0 ∨
        roundForm (cutLeft B) (cutRight B) u = 0) → middleFlip B (middleFlip B u) = u :=
      fun u hu => (flipMap_spec hκ.ne' (hcut u hu).1).2.1
    refine ⟨himage (F := middleFlip B)
        (fun u hu => ⟨hslid u (Or.inl hu), (hμ u (hcut u (Or.inl hu)).1).1 hu⟩)
        (fun u hu => ⟨(hμ u (hcut u (Or.inr hu)).1).2 hu, hinvol u (Or.inr hu)⟩),
      himage (F := middleFlip B)
        (fun u hu => ⟨hslid u (Or.inr hu), (hμ u (hcut u (Or.inr hu)).1).2 hu⟩)
        (fun u hu => ⟨(hμ u (hcut u (Or.inl hu)).1).1 hu, hinvol u (Or.inl hu)⟩), ?_⟩
    rw [(hcoreR l).1 hls] at hmem
    obtain ⟨⟨u, hu, hu'⟩, -⟩ := hmem
    obtain rfl := B.isDisc.injOn (B.window_subset (hOw u hu)) (B.window_subset hzw) (hu'.trans he)
    rw [he, hslid u (Or.inl hu)]
    intro h
    have hμu := B.isDisc.injOn (B.window_subset (hCw _ ((hμ u (hcut u (Or.inl hu)).1).1 hu)))
      (B.window_subset hzw) h
    have him' := congrArg Complex.im hμu
    have hn : 0 < Complex.normSq (u - (middlePole B : ℂ)) :=
      Complex.normSq_pos.2 (sub_ne_zero.2 (hcut u (Or.inl hu)).1)
    have hneg : (middleFlip B u).im < 0 := by
      simp only [middleFlip, flipMap, Complex.add_im, Complex.ofReal_im, zero_add, Complex.div_im,
        Complex.ofReal_re, zero_mul, zero_div, zero_sub, Complex.sub_im, sub_zero, neg_lt_zero]
      exact div_pos (mul_pos hκ him) hn
    linarith
  by_cases hlk : l = B.kept
  · obtain ⟨z, hzw, he, him⟩ := hpants (Or.inl hlk)
    rw [(hcoreR l).2 hlk, (hslidR l).2 hlk]
    refine ⟨himage (F := fun u => 2 * (m : ℂ) - u)
        (fun u hu => ⟨(hkept u (Or.inl hu)).1, (hkept u (Or.inl hu)).2.1 hu⟩)
        (fun u hu => ⟨(hkept u (Or.inr hu)).2.2 hu, sub_sub_cancel _ _⟩),
      himage (F := fun u => 2 * (m : ℂ) - u)
        (fun u hu => ⟨(hkept u (Or.inr hu)).1, (hkept u (Or.inr hu)).2.2 hu⟩)
        (fun u hu => ⟨(hkept u (Or.inl hu)).2.1 hu, sub_sub_cancel _ _⟩), ?_⟩
    rw [(hcoreR l).2 hlk] at hmem
    obtain ⟨⟨u, hu, hu'⟩, -⟩ := hmem
    have huw : u ∈ B.window := hcircle (by linarith) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      (Or.inr ⟨by linarith, by linarith⟩) u hu
    obtain rfl := B.isDisc.injOn (B.window_subset huw) (B.window_subset hzw) (hu'.trans he)
    rw [he, (hkept u (Or.inl hu)).1]
    intro h
    have h2w : (2 * (m : ℂ) - u) ∈ B.window := hcircle (by linarith)
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩) _
      ((hkept u (Or.inl hu)).2.1 hu)
    have him' := congrArg Complex.im (B.isDisc.injOn (B.window_subset h2w) (B.window_subset hzw) h)
    simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_mul, add_zero] at him'
    linarith
  have hl : l ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ l, hlk, hls⟩
  have hw8 : ∀ θ, |wave (1 / 8, 0) θ| ≤ 1 / 4 := fun θ =>
    (Isotopy.abs_wave_le _ θ).trans (by norm_num)
  have hid : ∀ θ t, |t| ≤ 1 / 4 → Φ (B.shell l (θ, t)) = E (B.shell l (θ, t)) := fun θ t ht => by
    rw [hΦv, hthin l hlk hls θ t ht,
      hτout _ (B.shell_window l hlk hls (θ, t) (ht.trans_lt (by norm_num)))]
  have hco : range (B.coreCurve l) = range fun θ => B.shell l (θ, 0) := B.range_coreCurve l
  have hsl : range (B.slidFamily l) = range fun θ => B.shell l (θ, wave (1 / 8, 0) θ) := by
    rw [B.range_slidFamily_of_ne hlk hls, B.band_of_ne hls]
  rw [hco, hsl, ← range_comp, ← range_comp]
  refine ⟨?_, ?_, ?_⟩
  · rw [← (Equiv.addRight π).surjective.range_comp (fun θ => B.shell l (θ, wave (1 / 8, 0) θ))]
    exact congrArg range (funext fun θ => (hid θ 0 (by norm_num)).trans ((hE l hl).1 θ))
  · rw [← (Equiv.addRight π).surjective.range_comp (fun θ => B.shell l (θ, 0))]
    exact congrArg range (funext fun θ => (hid θ _ (hw8 θ)).trans ((hE l hl).2 θ))
  · obtain ⟨θ₀, hθ₀, hsin⟩ : ∃ θ₀, top l = B.shell l (θ₀, 0) ∧ Real.sin θ₀ = 0 := by
      rw [hband hlk hls, Isotopy.topPoint, Isotopy.topAngle,
        Isotopy.waveArg_zero_sine (by norm_num), zero_add, B.band_of_ne hls]
      split_ifs
      exacts [⟨0, by simp [wave], Real.sin_zero⟩, ⟨π, by simp [wave], Real.sin_pi⟩]
    rw [hθ₀, hid θ₀ 0 (by norm_num), (hE l hl).1]
    intro h
    have hwv : wave (1 / 8, 0) (θ₀ + π) = 0 := by simp [wave, Real.sin_add_pi, hsin]
    rw [hwv] at h
    obtain ⟨-, k, hk'⟩ := (B.isBandFamily_shell.isBand l).injective (θ₀ + π, 0) (θ₀, 0)
      (by norm_num) (by norm_num) h
    have hk2 : ((2 * k : ℤ) : ℝ) = 1 := by
      push_cast
      refine mul_right_cancel₀ Real.pi_ne_zero ?_
      simp only at hk'
      linarith
    norm_cast at hk2
    omega

end FloerTheory.AbsoluteGrading

end
