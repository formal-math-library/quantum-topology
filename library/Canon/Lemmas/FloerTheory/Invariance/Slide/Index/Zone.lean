/-
Lemmas only: fixed points are off the zone of a thin slide for small parameters.
-/
import Canon.Lemmas.FloerTheory.Invariance.Slide.Index.Pants

/-!
# Points off the zone of a thin slide

A point off the circles before the slide and off the arc is, for small parameters, off both
families, outside the narrowed bands and where the domains of the pants vanish.  So the loops of
the thin pair can be asked to vanish at any finite set of such points, which meets every region
of a pair that does not see the slide.

## Main results

* `FloerTheory.Slide.exists_offZone`: the small parameters.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
open FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.Slide

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} {B : SlideFrame S d K}

/-- For small parameters the forms of the thin circles have at a point the signs of the circles
before the slide. -/
theorem eventually_forms {z : ℂ}
    (hzO : roundForm B.shape.oldLeft B.shape.oldRight z ≠ 0)
    (hzk : roundForm B.shape.keptLeft B.shape.keptRight z ≠ 0)
    (hseg : z.im = 0 → z.re < B.shape.oldRight ∨ B.shape.keptLeft < z.re) :
    ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η →
      (thinForm B ν η z ≠ 0 ∧ (thinForm B ν η z < 0 ↔
        roundForm B.shape.oldLeft B.shape.oldRight z < 0 ∨
          roundForm B.shape.keptLeft B.shape.keptRight z < 0)) ∧
      roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z ≠ 0 ∧
      (roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z < 0 ↔
        roundForm B.shape.keptLeft B.shape.keptRight z < 0) := by
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := nhdsWithin_le_nhds
  -- the translate of the kept circle
  have hk₁ : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z ≠ 0 ∧
      (roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z < 0 ↔
        roundForm B.shape.keptLeft B.shape.keptRight z < 0) := by
    have hc : Continuous fun η : ℝ =>
        roundForm (B.shape.keptLeft + η / 2) (B.shape.keptRight + η / 2) z := by
      unfold roundForm; fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [zero_div, add_zero] at h
    rcases hzk.lt_or_gt with hk | hk
    · exact (h.eventually (gt_mem_nhds hk)).mono fun η e => ⟨e.ne, iff_of_true e hk⟩
    · exact (h.eventually (lt_mem_nhds hk)).mono fun η e => ⟨e.ne', iff_of_false e.not_gt hk.not_gt⟩
  rcases hzk.lt_or_gt with hk | hk
  · refine ⟨1, one_pos, fun ν _ => hk₁.mono fun η h P => ⟨?_, h⟩⟩
    have := (thinForm_neg_of_roundForm P (t := 0) le_rfl (by linarith [P.η_pos]) (z := z)
      (by simpa using hk.le)).1
    exact ⟨this.ne, iff_of_true this (Or.inr hk)⟩
  rcases hzO.lt_or_gt with hO | hO
  · -- inside the old circle
    obtain ⟨hI, him⟩ := re_mem_Icc_of_roundForm_neg B.shape.old_lt.le hO
    have hx : z.re < B.shape.oldRight := by
      refine lt_of_le_of_ne hI.2 fun e => ?_
      rw [e] at him
      nlinarith [sq_nonneg z.im]
    refine ⟨(B.shape.oldRight - z.re) / oldWidth B, div_pos (by linarith)
      (by unfold oldWidth; linarith), fun ν hν => ?_⟩
    have hνW : ν * oldWidth B < B.shape.oldRight - z.re :=
      (lt_div_iff₀ (by unfold oldWidth; linarith)).1 hν.2
    have hc : Continuous fun η : ℝ => z.im ^ 2 -
        (z.re - (B.shape.oldLeft + η)) * (B.shape.oldRight + ν * η - z.re) := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [add_zero, mul_zero] at h
    filter_upwards [hk₁, h.eventually (gt_mem_nhds (sub_neg.2 him))] with η h1 h2 P
    refine ⟨?_, h1⟩
    have hσ : 2 * thinSigma B ν = oldWidth B * ν / 4 := by unfold thinSigma; ring
    have hle : z.re ≤ B.shape.oldRight + ν * η - 2 * thinSigma B ν := by
      nlinarith [mul_pos hν.1 P.η_pos]
    have e : (z.re - (B.shape.oldLeft + η)) * (B.shape.keptRight + η - z.re) *
        slidProfile B ν η z.re =
          (z.re - (B.shape.oldLeft + η)) * (B.shape.oldRight + ν * η - z.re) :=
      P.isThinShape.mul_thinProfile_of_le (h := √ν * outWidth B) hle
    have hneg : thinForm B ν η z < 0 := by rw [thinForm]; linarith
    exact ⟨hneg.ne, iff_of_true hneg (Or.inl hO)⟩
  -- outside both
  have hO' : (z.re - B.shape.oldLeft) * (B.shape.oldRight - z.re) < z.im ^ 2 := by
    rw [roundForm_eq] at hO; linarith
  have hk' : (z.re - B.shape.keptLeft) * (B.shape.keptRight - z.re) < z.im ^ 2 := by
    rw [roundForm_eq] at hk; linarith
  suffices H : ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η →
      0 < thinForm B ν η z by
    obtain ⟨ν₀, hν₀, H⟩ := H
    refine ⟨ν₀, hν₀, fun ν hν => ?_⟩
    filter_upwards [hk₁, H ν hν] with η h1 h2 P
    exact ⟨⟨(h2 P).ne', iff_of_false (h2 P).not_gt (not_or.2 ⟨hO.not_gt, hk.not_gt⟩)⟩, h1⟩
  rcases eq_or_ne z.im 0 with h0 | h0
  · -- on the axis beyond the diameter of the thin circle
    rw [h0] at hO' hk'
    refine ⟨1, one_pos, fun ν _ => ?_⟩
    have hout : z.re < B.shape.oldLeft ∨ B.shape.keptRight < z.re := by
      rcases hseg h0 with h | h
      · exact Or.inl (lt_of_not_ge fun e => by nlinarith)
      · exact Or.inr (lt_of_not_ge fun e => by nlinarith)
    rcases hout with h | h
    · filter_upwards with η P
      rw [thinForm, h0]
      have := P.η_pos
      nlinarith [mul_pos (mul_pos (show 0 < B.shape.oldLeft + η - z.re by linarith)
        (show 0 < B.shape.keptRight + η - z.re by linarith [B.shape.kept_lt]))
          (P.slidProfile_pos z.re)]
    · filter_upwards [hid.eventually (gt_mem_nhds (sub_pos.2 h))] with η hη P
      simp only [id_eq] at hη
      rw [thinForm, h0]
      have := P.η_pos
      have := P.η_le
      nlinarith [mul_pos (mul_pos (show 0 < z.re - (B.shape.oldLeft + η) by linarith)
        (show 0 < z.re - (B.shape.keptRight + η) by linarith)) (P.slidProfile_pos z.re)]
  · -- off the axis
    have hy : 0 < z.im ^ 2 := by positivity
    have hW : 0 < outWidth B := by
      unfold outWidth; linarith [B.shape.kept_lt]
    refine ⟨z.im ^ 2 / (2 * outWidth B ^ 2), by positivity, fun ν hν => ?_⟩
    have hνW : ν * outWidth B ^ 2 < z.im ^ 2 / 2 := by
      have := (lt_div_iff₀ (by positivity)).1 hν.2
      linarith
    have hc : Continuous fun η : ℝ =>
        max ((z.re - (B.shape.oldLeft + η)) * (B.shape.oldRight + ν * η - z.re))
          ((z.re - (B.shape.keptLeft - η)) * (B.shape.keptRight + η - z.re)) := by fun_prop
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [add_zero, mul_zero, sub_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (max_lt hO' hk'))] with η hη P
    by_cases hx : z.re ∈ Ioo (B.shape.oldLeft + η) (B.shape.keptRight + η)
    swap
    · by_contra hneg
      rcases (not_lt.1 hneg).lt_or_eq with e | e
      · exact hx (re_mem_Ioo_of_thinForm_neg P e)
      · rw [thinForm] at e
        have hk0 := P.slidProfile_pos z.re
        rcases not_and_or.1 hx with hc' | hc'
        · have h1 : z.re ≤ B.shape.oldLeft + η := not_lt.1 hc'
          have h2 : z.re ≤ B.shape.keptRight + η := by linarith [P.η_pos, B.shape.kept_lt]
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) hk0.le]
        · have h1 : B.shape.keptRight + η ≤ z.re := not_lt.1 hc'
          have h2 : B.shape.oldLeft + η ≤ z.re := by linarith [P.η_pos, B.shape.kept_lt]
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)) hk0.le]
    obtain ⟨g, hg, hg'⟩ := exists_between (max_lt hη (half_lt_self hy))
    have hle := P.isThinShape.mul_thinProfile_le (h := √ν * outWidth B) (g := g) hx
      (fun _ => ((le_max_left _ _).trans (le_max_left _ _)).trans hg.le)
      (fun _ => ((le_max_right _ _).trans (le_max_left _ _)).trans hg.le)
      fun _ _ => by
        rw [mul_pow, Real.sq_sqrt hν.1.le]
        exact hνW.le.trans ((le_max_right _ _).trans hg.le)
    have e : (z.re - (B.shape.oldLeft + η)) * (B.shape.keptRight + η - z.re) *
        slidProfile B ν η z.re ≤ g := hle
    rw [thinForm]
    linarith

/-- **One point.** -/
theorem exists_offZone_point {y : S} (hy : ∀ l, y ∉ range (B.coreCurve l))
    (harc : y ∉ B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) :
    ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η →
      y ∈ offCurves (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) ∧
      (thinDomain B ν η B.slid y = 0 ∧ thinDomain B ν η B.kept y = 0) ∧
      ∀ l, l ≠ B.slid → l ≠ B.kept → ∀ q : ℝ × ℝ, |q.2| < √η → B.shell l q ≠ y := by
  classical
  obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
  simp only [oldWidth, keptWidth] at b1 b2
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds
  -- the narrowed bands
  have hband : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ l, l ≠ B.slid → l ≠ B.kept →
      ∀ q : ℝ × ℝ, |q.2| < √η → B.shell l q ≠ y := by
    refine eventually_all.2 fun l => ?_
    by_cases hl : ∃ q₀ : ℝ × ℝ, |q₀.2| < 1 ∧ B.shell l q₀ = y
    · obtain ⟨q₀, hq₀, he⟩ := hl
      have h0 : q₀.2 ≠ 0 := fun e => hy l (by
        rw [B.range_coreCurve]
        exact ⟨q₀.1, by rw [← he, ← e]⟩)
      filter_upwards [hsqrt.eventually (gt_mem_nhds (abs_pos.2 h0))] with η hη _ _ q hq e
      have := ((B.isBandFamily_shell.isBand l).injective q q₀ (hq.trans (hη.trans hq₀)) hq₀
        (e.trans he.symm)).1
      rw [this] at hq
      exact lt_asymm hq hη
    · filter_upwards [hsqrt.eventually (gt_mem_nhds one_pos)] with η hη _ _ q hq e
      exact hl ⟨q, hq.trans hη, e⟩
  -- off the thin circles outside the pants
  have hother : ∀ {ν η : ℝ}, IsThinParam B ν η →
      (∀ l, l ≠ B.slid → l ≠ B.kept → ∀ q : ℝ × ℝ, |q.2| < √η → B.shell l q ≠ y) →
      ∀ l, ¬(l = B.slid ∨ l = B.kept) → y ∉ range (thinFamily B ν η l) := by
    intro ν η P hb l hl
    rw [thinFamily_other B ν η (not_or.1 hl).1 (not_or.1 hl).2,
      B.isBandFamily_shell.range_bandCurve]
    rintro ⟨t, rfl⟩
    refine hb l (not_or.1 hl).1 (not_or.1 hl).2 _ ?_ rfl
    refine (show |wave ((η, 0) : ℝ × ℝ) t| ≤ η from
      (abs_wave_le _ t).trans (by simp [abs_of_pos P.η_pos])).trans_lt ?_
    rw [Real.lt_sqrt P.η_pos.le]
    nlinarith [P.η_pos, P.η_lt]
  by_cases hyW : y ∈ B.chart '' B.window
  · obtain ⟨z, hz, rfl⟩ := hyW
    have hinj := B.isDisc.injOn
    have hO : roundForm B.shape.oldLeft B.shape.oldRight z ≠ 0 := fun e => hy B.slid
      (by rw [range_coreCurve_round.1]; exact mem_image_of_mem _ e)
    have hk : roundForm B.shape.keptLeft B.shape.keptRight z ≠ 0 := fun e => hy B.kept
      (by rw [range_coreCurve_round.2]; exact mem_image_of_mem _ e)
    have hseg : z.im = 0 → z.re < B.shape.oldRight ∨ B.shape.keptLeft < z.re := by
      intro h0
      by_contra! h
      refine harc ⟨z, ?_, rfl⟩
      rw [segment_eq_image]
      have hd : 0 < B.shape.keptLeft - B.shape.oldRight := by linarith
      refine ⟨(z.re - B.shape.oldRight) / (B.shape.keptLeft - B.shape.oldRight),
        ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, Complex.ext ?_ ?_⟩
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
        field_simp
        ring
      · simp [h0, Complex.div_im]
    obtain ⟨ν₀, hν₀, H⟩ := eventually_forms hO hk hseg
    refine ⟨ν₀, hν₀, fun ν hν => ?_⟩
    filter_upwards [H ν hν, hband] with η hη hb P
    obtain ⟨⟨hT0, hT⟩, hk10, hk1⟩ := hη P
    refine ⟨(chart_mem_offCurves_iff P hz).2 ⟨hT0, hO, hk, hk10⟩, ?_, hb⟩
    obtain ⟨e1, e2⟩ := thinDomain_chart P hz
    rw [e1, e2]
    have hdis : roundForm B.shape.oldLeft B.shape.oldRight z < 0 →
        ¬roundForm B.shape.keptLeft B.shape.keptRight z < 0 := fun h h' => lt_asymm h
      (thinForm_neg_of_roundForm P (t := 0) le_rfl (by linarith [P.η_pos]) (z := z)
        (by simpa using h'.le)).2
    constructor
    · by_cases h : roundForm B.shape.oldLeft B.shape.oldRight z < 0
      · rw [if_pos (hT.2 (Or.inl h)), if_pos h, if_neg (hdis h)]; rfl
      · by_cases h' : roundForm B.shape.keptLeft B.shape.keptRight z < 0
        · rw [if_pos (hT.2 (Or.inr h')), if_neg h, if_pos h']; rfl
        · rw [if_neg fun e => (hT.1 e).elim h h', if_neg h, if_neg h']; rfl
    · by_cases h : roundForm B.shape.keptLeft B.shape.keptRight z < 0
      · rw [if_pos (hk1.2 h), if_pos h, sub_self]
      · rw [if_neg (mt hk1.1 h), if_neg h, sub_self]
  · refine ⟨1, one_pos, fun ν _ => ?_⟩
    filter_upwards [hband] with η hb P
    refine ⟨?_, ⟨(thinDomain_eq_zero _).1 (Or.inl rfl) hyW,
      (thinDomain_eq_zero _).1 (Or.inr rfl) hyW⟩, hb⟩
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, comp_apply, not_or,
      not_exists]
    refine ⟨hy, fun l h => ?_⟩
    by_cases hlp : l = B.slid ∨ l = B.kept
    · exact hyW (((range_subset_pants P).1 hlp).2 h)
    · exact hother P hb l hlp h

/-- **A finite set off the circles before the slide and off the arc is off the zone** for small
parameters. -/
theorem exists_offZone {Q : Set S} (hQ : Q.Finite)
    (hQc : ∀ y ∈ Q, ∀ l, y ∉ range (B.coreCurve l))
    (hQarc : Disjoint Q (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)) :
    ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η →
      Q ⊆ offCurves (range ∘ B.coreCurve) (range ∘ thinFamily B ν η) ∧
      (∀ y ∈ Q, thinDomain B ν η B.slid y = 0 ∧ thinDomain B ν η B.kept y = 0) ∧
      ∀ l, l ≠ B.slid → l ≠ B.kept → ∀ y ∈ Q, ∀ q : ℝ × ℝ, |q.2| < √η → B.shell l q ≠ y := by
  induction Q, hQ using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun ν _ => Eventually.of_forall fun η _ =>
      ⟨empty_subset _, fun _ h => absurd h (notMem_empty _),
        fun _ _ _ _ h => absurd h (notMem_empty _)⟩⟩
  | @insert y Q _ _ ih =>
    obtain ⟨ν₁, hν₁, H₁⟩ := ih (fun u hu => hQc u (mem_insert_of_mem _ hu))
      (hQarc.mono_left (subset_insert _ _))
    obtain ⟨ν₂, hν₂, H₂⟩ := exists_offZone_point (hQc y (mem_insert _ _))
      (disjoint_left.1 hQarc (mem_insert _ _))
    refine ⟨min ν₁ ν₂, lt_min hν₁ hν₂, fun ν hν => ?_⟩
    filter_upwards [H₁ ν ⟨hν.1, hν.2.trans_le (min_le_left _ _)⟩,
      H₂ ν ⟨hν.1, hν.2.trans_le (min_le_right _ _)⟩] with η h₁ h₂ P
    obtain ⟨a1, a2, a3⟩ := h₁ P
    obtain ⟨c1, c2, c3⟩ := h₂ P
    exact ⟨insert_subset c1 a1, fun u hu => hu.elim (fun e => e ▸ c2) (a2 u),
      fun l hs hk u hu => hu.elim (fun e => e ▸ c3 l hs hk) (a3 l hs hk u)⟩

end FloerTheory.Slide

end
