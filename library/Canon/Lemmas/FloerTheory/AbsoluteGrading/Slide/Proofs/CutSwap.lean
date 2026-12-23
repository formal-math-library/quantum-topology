/-
A diffeomorphism that exchanges the old and the slid circle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Slide.Proofs.Glue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Slide.Proofs.MiddleExchange

/-!
# The old and the slid circle exchanged

The middle map on the region between the circle in the lens and its image, glued to the exchange
of these two outside, is an orientation preserving diffeomorphism of the surface which is the
inversion on the old and the slid circle and fixes everything else that matters in a slide.

## Main results

* `FloerTheory.AbsoluteGrading.exists_cutSwap`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.HS
open FloerAnalysis.Isotopy (IsDiagramFamily)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- **The exchange of the old and the slid circle.** -/
theorem exists_cutSwap (hk : D.k = 1) (hw : range D.w ⊆ K)
    (hb : IsDiagramFamily D B.coreCurve) :
    ∃ Φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ y : ℂ →L[ℝ] ℂ).det) ∧ (∀ j, Φ (D.w j) = D.w j) ∧
      (∀ z, (roundForm B.shape.oldLeft B.shape.oldRight z = 0 ∨
        roundForm (cutLeft B) (cutRight B) z = 0) →
          z ≠ middlePole B ∧ Φ (B.chart z) = B.chart (middleFlip B z)) ∧
      (∀ z : ℂ, |‖z - (middleCentre B : ℂ)‖ - middleRadius B| ≤ B.δ / 16 →
        Φ (B.chart z) = B.chart z) ∧
      ∀ l, l ≠ B.kept → l ≠ B.slid → ∀ θ t, |t| ≤ 1 / 4 →
        Φ (B.shell l (θ, t)) = B.shell l (θ, t) := by
  by_contra hG
  obtain ⟨C⟩ := nonempty_lensCircle B
  obtain ⟨e, hedet, hew, heU, hean, heedge, heband⟩ := C.exists_middleExchange hk hw hb
  obtain ⟨hδ, o1, o2, o3, o4, o5⟩ := middle_order B
  obtain ⟨g1, g2, g3⟩ := cut_order B
  obtain ⟨hp1, hp2, hκ, -⟩ := flipPole_spec g1 g2 g3
  obtain ⟨⟨b0, b1, b2, b3, b4⟩, ⟨b5, b6, b7, b8⟩, ⟨b9, b10, b11⟩, r0, r1, r2⟩ := C.bounds
  obtain ⟨f, g, hfg, hcres, hout, hdisc⟩ := exists_middleMap g1 g2 g3
    (m := middleCentre B) (R₁ := middleRadius B + B.δ / 8) (R₂ := middleRadius B + B.δ / 4)
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine hG ?_
  set p := middlePole B
  have hpne : ∀ z, 0 < C.inner z → z ≠ (p : ℂ) := fun z hz e' => by
    rw [e', LensCircle.inner, roundForm_eq] at hz
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hz
    nlinarith
  -- the two maps keep the region between the circles
  have hM : ∀ F : ℂ → ℂ,
      (∀ z ∈ crescent B.shape.oldLeft (cutLeft B) B.shape.oldRight (cutRight B),
        F z ∈ crescent B.shape.oldLeft (cutLeft B) B.shape.oldRight (cutRight B)) →
      (∀ z, z ∉ crescent B.shape.oldLeft (cutLeft B) B.shape.oldRight (cutRight B) →
        z ≠ (p : ℂ) → F z = middleFlip B z) →
      ∀ z ∈ C.between, C.outer (F z) < 0 ∧ 0 < C.inner (F z) := by
    intro F hc ho z hz
    by_cases h : z ∈ crescent B.shape.oldLeft (cutLeft B) B.shape.oldRight (cutRight B)
    · obtain ⟨h1, h2⟩ := hc z h
      exact ⟨roundForm_neg_of_nested (by linarith) (g2.le.trans g3.le) b7 h1.le,
        lt_of_not_ge fun h' => h2.not_gt (C.signs.1 h')⟩
    · have hne := hpne z hz.2.1
      rw [ho z h hne]
      obtain ⟨hμp, hμμ, -⟩ := flipMap_spec hκ.ne' hne
      refine ⟨(roundForm_flipMap_iff hκ b2 b3 hne).1.2 hz.2.1,
        (roundForm_flipMap_iff hκ b2 b3 hμp).1.1 ?_⟩
      rw [hμμ]
      exact hz.1
  have hbij : BijOn f C.between C.between := by
    refine InvOn.bijOn (f' := g) ⟨fun z hz => (hfg z (hpne z hz.2.1)).2.2.1,
      fun z hz => (hfg z (hpne z hz.2.1)).2.2.2.1⟩ (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨h1, h2⟩ := hM f (fun u hu => (hcres u hu).1) (fun u hu hup => (hout u hu hup).1) z hz
      refine ⟨h1, h2, lt_of_not_ge fun h => ?_⟩
      have he : g (f z) = f z := (hdisc _ (by linarith)).2
      rw [(hfg z (hpne z hz.2.1)).2.2.1] at he
      exact hz.2.2.not_ge (by rw [he]; exact h)
    · obtain ⟨h1, h2⟩ := hM g (fun u hu => (hcres u hu).2) (fun u hu hup => (hout u hu hup).2) z hz
      refine ⟨h1, h2, lt_of_not_ge fun h => ?_⟩
      have he : f (g z) = g z := (hdisc _ (by linarith)).1
      rw [(hfg z (hpne z hz.2.1)).2.2.2.1] at he
      exact hz.2.2.not_ge (by rw [he]; exact h)
  -- the compact region
  have hc' : ∀ x y, Continuous (roundForm x y) := fun x y => by unfold roundForm; fun_prop
  have hn : Continuous fun z : ℂ => ‖z - (middleCentre B : ℂ)‖ := by fun_prop
  set T : Set ℂ := {z | C.outer z ≤ 0 ∧ 0 ≤ C.inner z ∧
    middleRadius B ≤ ‖z - (middleCentre B : ℂ)‖}
  have hTw : T ⊆ B.window := fun z hz => C.subset_window.2.2.2.1 ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
  have hT : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le (hc' _ _) continuous_const).inter
      ((isClosed_le continuous_const (hc' _ _)).inter (isClosed_le continuous_const hn)))
      (Bornology.IsBounded.subset (Metric.isBounded_closedBall
        (x := (((C.farLeft + C.farRight) / 2 : ℝ) : ℂ)) (r := (C.farRight - C.farLeft) / 2))
        fun z hz => ?_)
    have h1 := hz.1
    rw [LensCircle.outer, roundForm_eq_norm] at h1
    exact mem_closedBall_iff_norm.2
      (le_of_pow_le_pow_left₀ two_ne_zero (by linarith) (sub_nonpos.1 h1))
  have hUT : C.between ⊆ T := fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hU : IsOpen C.between := (isOpen_lt (hc' _ _) continuous_const).inter
    ((isOpen_lt continuous_const (hc' _ _)).inter (isOpen_lt continuous_const hn))
  have hdone : ∀ z, C.outer z < 0 ∧ 0 < C.inner z ∧ middleRadius B < ‖z - (middleCentre B : ℂ)‖ →
      z ∈ C.between := fun z h => h
  obtain ⟨Φ, hdet, hΦU, hΦo⟩ := exists_gluedDiffeomorph B.isDisc hU hT hUT
    (hTw.trans B.window_subset) (f := f)
    (fun z hz => ⟨(hfg z (hpne z hz.2.1)).2.2.2.2.1, (hfg z (hpne z hz.2.1)).2.2.2.2.2.2⟩)
    hbij e hedet heU (fun z hz hzU => by
      by_cases h : C.inner z = 0 ∨ C.outer z = 0
      · filter_upwards [heedge z h] with u ⟨hu, hup, hucr⟩ _
        rw [hu, (hout u hucr hup).1]
      · push Not at h
        have hr : ‖z - (middleCentre B : ℂ)‖ = middleRadius B := hz.2.2.antisymm'
          (le_of_not_gt fun h' => hzU ⟨hz.1.lt_of_ne h.2, hz.2.1.lt_of_ne' h.1, h'⟩)
        filter_upwards [hn.continuousAt.eventually (Metric.ball_mem_nhds _
          (show 0 < B.δ / 8 by linarith))] with u hu _
        rw [hr, Real.dist_eq] at hu
        rw [hean u hu.le, (hdisc u (sub_le_iff_le_add'.1 (abs_lt.1 hu).2.le)).1])
  have hw' : ∀ {y}, y ∉ B.chart '' B.window → Φ y = e y := fun {y} hy =>
    hΦo y fun h => hy (image_mono (hUT.trans hTw) h)
  refine ⟨Φ, hdet, fun j => ?_, fun z hz => ?_, fun z hz => ?_, fun l hlk hls θ t ht => ?_⟩
  · rw [hw' fun h => disjoint_left.1 B.disjoint_avoid h (hw (mem_range_self j)), hew]
  · have h : C.outer z < 0 ∧ 0 < C.inner z ∧
        z ∉ crescent B.shape.oldLeft (cutLeft B) B.shape.oldRight (cutRight B) := by
      rcases hz with hz | hz
      · exact ⟨C.signs.2.1 hz.le, lt_of_not_ge fun h' => (C.signs.1 h').ne hz,
          fun h' => h'.2.ne' hz⟩
      · exact ⟨roundForm_neg_of_nested (by linarith) (g2.le.trans g3.le) b7 hz.le,
          lt_of_not_ge fun h' => (roundForm_neg_of_nested (p := cutLeft B) (q := cutRight B)
            b1 (by linarith) (b4.le.trans_lt g3) h').ne hz, fun h' => h'.1.ne hz⟩
    have hρ : middleRadius B < ‖z - (middleCentre B : ℂ)‖ := lt_of_not_ge fun h' => by
      obtain ⟨-, -, s1, s2⟩ := C.middle_signs (z := z) (by linarith)
      rcases hz with hz | hz
      exacts [s1.ne' hz, s2.ne hz]
    exact ⟨hpne z h.2.1,
      by rw [hΦU z (hdone z ⟨h.1, h.2.1, hρ⟩), (hout z h.2.2 (hpne z h.2.1)).1]⟩
  · obtain ⟨z1, z2⟩ := abs_le.1 hz
    by_cases hzU : z ∈ C.between
    · rw [hΦU z hzU, (hdisc z (by linarith)).1]
    · obtain ⟨s1, s2, -⟩ := C.middle_signs (z := z) (by linarith)
      have hzw : z ∈ B.window := C.subset_window.2.2.2.1 ⟨s2.le, s1.le, by linarith⟩
      rw [hΦo (B.chart z) fun ⟨u, hu, he⟩ => hzU (B.isDisc.injOn
        (B.window_subset (hTw (hUT hu))) (B.window_subset hzw) he ▸ hu)]
      exact hean z (hz.trans (by linarith))
  · rw [hw' (B.shell_window l hlk hls (θ, t) (ht.trans_lt (by norm_num))), heband l hlk hls θ t ht]

end FloerTheory.AbsoluteGrading

end
