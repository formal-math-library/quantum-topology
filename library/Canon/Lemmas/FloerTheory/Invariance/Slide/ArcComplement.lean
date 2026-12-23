/-
Points off the circles before a slide and off its arc are joined to the avoided set there.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.SlideFarData
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTranslates

/-!
# The complement of the circles and the arc

The pants without their two inner circles and the arc between them are connected, since each of
their points is joined to the outer circle by a vertical segment.  So the arc does not separate
the components of the complement of the circles before the slide: where each of these holds a
point of the avoided set, every point off the circles and the arc lies on a compact connected set
off both that leaves the window.

## Main results

* `FloerTheory.Slide.isPreconnected_openPants`: the punctured pants are connected.
* `FloerTheory.Slide.exists_escape`: the sets that leave the window.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.HS FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.Slide

/-- **The pants without the inner circles and the arc** are connected. -/
theorem isPreconnected_openPants (p : PantsShape) :
    IsPreconnected {z : ℂ | roundForm p.outLeft p.outRight z ≤ 0 ∧
      0 < roundForm p.oldLeft p.oldRight z ∧ 0 < roundForm p.keptLeft p.keptRight z ∧
      ¬(z.im = 0 ∧ z.re ∈ Icc p.oldRight p.keptLeft)} := by
  obtain ⟨h1, h2, h3, h4, h5⟩ : p.outLeft < p.oldLeft ∧ p.oldLeft < p.oldRight ∧
      p.oldRight < p.keptLeft ∧ p.keptLeft < p.keptRight ∧ p.keptRight < p.outRight :=
    ⟨p.outLeft_lt, p.old_lt, p.oldRight_lt, p.kept_lt, p.keptRight_lt⟩
  set E := {z : ℂ | roundForm p.outLeft p.outRight z ≤ 0 ∧
    0 < roundForm p.oldLeft p.oldRight z ∧ 0 < roundForm p.keptLeft p.keptRight z ∧
    ¬(z.im = 0 ∧ z.re ∈ Icc p.oldRight p.keptLeft)}
  set C := range (roundCurve p.outLeft p.outRight)
  have hC : IsPreconnected C := isPreconnected_range (by unfold roundCurve; fun_prop)
  have hCE : C ⊆ E := by
    rintro _ ⟨u, rfl⟩
    have h0 := roundForm_roundCurve p.outLeft p.outRight u
    rw [roundForm_eq] at h0
    have hI := mem_Icc_of_form_nonpos (by linarith : p.outLeft ≤ p.outRight) h0.le
    have hpos : ∀ {c e : ℝ}, p.outLeft < c → c < e → e < p.outRight →
        0 < roundForm c e (roundCurve p.outLeft p.outRight u) := fun {c e} hc hce he => by
      rw [roundForm_eq]
      set x := (roundCurve p.outLeft p.outRight u).re
      have key : (p.outRight - p.outLeft) * ((x - c) * (x - e) +
          (roundCurve p.outLeft p.outRight u).im ^ 2) =
          (p.outRight - x) * ((c - p.outLeft) * (e - p.outLeft)) +
            (x - p.outLeft) * ((p.outRight - c) * (p.outRight - e)) := by
        linear_combination (p.outRight - p.outLeft) * h0
      refine pos_of_mul_pos_right (b := _) ?_ (show 0 ≤ p.outRight - p.outLeft by linarith)
      rw [key]
      have q1 := mul_pos (sub_pos.2 hc) (show 0 < e - p.outLeft by linarith)
      have q2 := mul_pos (show 0 < p.outRight - c by linarith) (sub_pos.2 he)
      rcases hI.1.eq_or_lt with h | h
      · nlinarith
      · nlinarith [mul_pos (sub_pos.2 h) q2, mul_nonneg (sub_nonneg.2 hI.2) q1.le]
    refine ⟨(roundForm_roundCurve _ _ u).le, hpos h1 h2 (by linarith), hpos (by linarith) h4 h5,
      fun h => ?_⟩
    rw [h.1] at h0
    nlinarith [h.2.1, h.2.2]
  refine isPreconnected_of_forall (roundCurve p.outLeft p.outRight 1) fun z hz => ?_
  obtain ⟨ho, hold, hkept, hseg⟩ := hz
  rw [roundForm_eq] at ho hold hkept
  set T := -((z.re - p.outLeft) * (z.re - p.outRight)) with hT
  have hT0 : z.im ^ 2 ≤ T := by rw [hT]; linarith
  -- the end of the segment on the outer circle
  obtain ⟨y₁, hy₁, hsign⟩ : ∃ y : ℝ, y ^ 2 = T ∧ ∀ w ∈ uIcc z.im y, z.im ^ 2 ≤ w ^ 2 ∧ w ^ 2 ≤ T ∧
      (w = 0 → z.im = 0) := by
    have hs : √T ^ 2 = T := Real.sq_sqrt ((sq_nonneg _).trans hT0)
    have habs : |z.im| ≤ √T := Real.abs_le_sqrt hT0
    rcases le_total 0 z.im with h | h
    · refine ⟨√T, hs, fun w hw => ?_⟩
      rw [uIcc_of_le ((le_abs_self _).trans habs)] at hw
      exact ⟨pow_le_pow_left₀ h hw.1 2, hs ▸ pow_le_pow_left₀ (h.trans hw.1) hw.2 2,
        fun e => le_antisymm (e ▸ hw.1) h⟩
    · refine ⟨-√T, by rw [neg_sq, hs], fun w hw => ?_⟩
      rw [uIcc_of_ge (by linarith [(abs_le.1 habs).1])] at hw
      exact ⟨by nlinarith [hw.2], by nlinarith [hw.1, hw.2], fun e => le_antisymm h (e ▸ hw.2)⟩
  set V := (fun w : ℝ => (⟨z.re, w⟩ : ℂ)) '' uIcc z.im y₁
  have hV : IsPreconnected V := isPreconnected_uIcc.image _
    (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hVE : V ⊆ E := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hlo, hhi, hzero⟩ := hsign w hw
    refine ⟨?_, ?_, ?_, fun h => hseg ⟨hzero h.1, h.2⟩⟩ <;> rw [roundForm_eq] <;>
      simp only [hT] at hhi ⊢ <;> linarith
  have hmeet : (⟨z.re, y₁⟩ : ℂ) ∈ C := by
    show _ ∈ range _
    rw [range_roundCurve (by linarith)]
    show roundForm _ _ _ = 0
    rw [roundForm_eq]
    simp only [hy₁, hT]
    ring
  exact ⟨V ∪ C, union_subset hVE hCE, Or.inr ⟨1, rfl⟩, Or.inl ⟨z.im, left_mem_uIcc, rfl⟩,
    hV.union _ ⟨y₁, right_mem_uIcc, rfl⟩ hmeet hC⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {K : Set S} (B : SlideFrame S d K)

/-- **A point off the circles and the arc leaves the window** on a compact connected set off
both, when every component of the complement of the circles holds a point of the avoided set. -/
theorem exists_escape
    (hcomp : ∀ p ∉ circleSet B.coreCurve,
      ∃ w ∈ K, w ∈ connectedComponentIn (circleSet B.coreCurve)ᶜ p)
    {q : S} (hq : q ∉ circleSet B.coreCurve)
    (hqA : q ∉ B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) :
    ∃ Γ : Set S, IsCompact Γ ∧ IsPreconnected Γ ∧ q ∈ Γ ∧
      (∃ w ∈ Γ, w ∉ B.chart '' B.window) ∧
      Disjoint Γ (circleSet B.coreCurve ∪
        B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  set A := B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft
  set X := circleSet B.coreCurve
  set O := (X ∪ A)ᶜ with hO
  have hcont : ContinuousOn B.chart B.window :=
    B.isDisc.contMDiffOn.continuousOn.mono B.window_subset
  have hXc : IsClosed X := isClosed_iUnion_of_finite fun l =>
    (isCompact_range (B.isSmoothEmbedding_coreCurve l).isEmbedding.continuous).isClosed
  have hAc : IsClosed A := by
    refine ((IsCompact.image_of_continuousOn ?_ (hcont.mono (segment_subset_window B))).isClosed)
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hOo : IsOpen O := (hXc.union hAc).isOpen_compl
  have hqO : q ∈ O := fun h => h.elim hq hqA
  set C := connectedComponentIn Xᶜ q
  set D := connectedComponentIn O q
  obtain ⟨w, hwK, hwC⟩ := hcomp q hq
  have hKwin : ∀ {u}, u ∈ K → u ∉ B.chart '' B.window := fun hu h =>
    disjoint_left.1 B.disjoint_avoid h hu
  have hwO : w ∈ O := fun h => h.elim (connectedComponentIn_subset _ _ hwC) fun h =>
    hKwin hwK (image_mono (segment_subset_window B) h)
  -- the punctured pants
  set E := {z : ℂ | roundForm B.shape.outLeft B.shape.outRight z ≤ 0 ∧
    0 < roundForm B.shape.oldLeft B.shape.oldRight z ∧
    0 < roundForm B.shape.keptLeft B.shape.keptRight z ∧
    ¬(z.im = 0 ∧ z.re ∈ Icc B.shape.oldRight B.shape.keptLeft)}
  have hEw : E ⊆ B.window := fun z hz => B.pants_subset_window ⟨hz.1, hz.2.1.le, hz.2.2.1.le⟩
  have hEO : B.chart '' E ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩ (h | ⟨z', hz', e⟩)
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h
      have hinj : ∀ {a b : ℝ}, roundCircle a b ⊆ B.window → B.chart z ∈ B.chart '' roundCircle a b →
          roundForm a b z = 0 := fun hsub h =>
        (B.isDisc.injOn.mem_image_iff (hsub.trans B.window_subset)
          (B.window_subset (hEw hz))).1 h
      obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
      simp only [oldWidth, keptWidth] at b1 b2
      by_cases hs : l = B.slid
      · subst hs
        rw [range_coreCurve_round.1] at hl
        refine hz.2.1.ne' (hinj ?_ hl)
        rw [← range_roundCurve B.shape.old_lt]
        exact B.range_roundCurve_subset_window B.shape.old_lt
          (Or.inl (Or.inl ⟨by linarith, by linarith⟩)) (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
      by_cases hk : l = B.kept
      · subst hk
        rw [range_coreCurve_round.2] at hl
        refine hz.2.2.1.ne' (hinj ?_ hl)
        rw [← range_roundCurve B.shape.kept_lt]
        exact B.range_roundCurve_subset_window B.shape.kept_lt
          (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩)
      rw [B.range_coreCurve] at hl
      obtain ⟨θ, hθ⟩ := hl
      exact B.shell_window l hk hs (θ, 0) (by simp) ⟨z, hEw hz, hθ.symm⟩
    · obtain rfl := B.isDisc.injOn (B.window_subset (segment_subset_window B hz'))
        (B.window_subset (hEw hz)) e
      exact hz.2.2.2 (and_comm.1 ((mem_segment_iff B).1 hz'))
  have hEc : IsPreconnected (B.chart '' E) :=
    (isPreconnected_openPants B.shape).image _ (hcont.mono hEw)
  -- a component of `O` that stops at the arc contains the punctured pants
  have key : ∀ p, p ∈ O → p ∈ C → C ⊆ connectedComponentIn O p ∨
      B.chart '' E ⊆ connectedComponentIn O p := by
    intro p hpO hpC
    set P := connectedComponentIn O p
    have hP : IsOpen P := hOo.connectedComponentIn
    by_cases hclos : closure P ∩ C ⊆ P
    · refine Or.inl (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hP
        ⟨p, hpC, mem_connectedComponentIn hpO⟩ hclos)
    refine Or.inr ?_
    obtain ⟨x, ⟨hxcl, hxC⟩, hxP⟩ := not_subset.1 hclos
    have hxA : x ∈ A := by
      by_contra hxA
      have hxO : x ∈ O := fun h => h.elim (connectedComponentIn_subset _ _ hxC) hxA
      obtain ⟨u, hu, hu'⟩ := mem_closure_iff_nhds.1 hxcl _
        (hOo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxO))
      exact hxP (((connectedComponentIn_eq hu).trans (connectedComponentIn_eq hu').symm).subset
        (mem_connectedComponentIn hxO))
    obtain ⟨z, hz, rfl⟩ := hxA
    obtain ⟨hre, him⟩ := (mem_segment_iff B).1 hz
    have hXz : B.chart z ∉ X := connectedComponentIn_subset _ _ hxC
    obtain ⟨h1, h2, h3⟩ : B.shape.oldRight < B.shape.keptLeft ∧
        B.shape.outLeft < B.shape.oldLeft ∧ B.shape.keptRight < B.shape.outRight :=
      ⟨B.shape.oldRight_lt, B.shape.outLeft_lt, B.shape.keptRight_lt⟩
    have := B.shape.old_lt
    have := B.shape.kept_lt
    have hne : z.re ≠ B.shape.oldRight ∧ z.re ≠ B.shape.keptLeft := by
      constructor <;> intro e <;> refine hXz (mem_iUnion.2 ?_)
      · refine ⟨B.slid, (range_coreCurve_round (B := B)).1.symm.subset ⟨z, ?_, rfl⟩⟩
        show roundForm _ _ z = 0
        rw [roundForm_eq, him, e]
        ring
      · refine ⟨B.kept, (range_coreCurve_round (B := B)).2.symm.subset ⟨z, ?_, rfl⟩⟩
        show roundForm _ _ z = 0
        rw [roundForm_eq, him, e]
        ring
    have hlo : B.shape.oldRight < z.re := hre.1.lt_of_ne (Ne.symm hne.1)
    have hhi : z.re < B.shape.keptLeft := hre.2.lt_of_ne hne.2
    set N := {v : ℂ | roundForm B.shape.outLeft B.shape.outRight v < 0 ∧
      0 < roundForm B.shape.oldLeft B.shape.oldRight v ∧
      0 < roundForm B.shape.keptLeft B.shape.keptRight v}
    have hform : ∀ a b, Continuous (roundForm a b) := fun a b => by unfold roundForm; fun_prop
    have hNo : IsOpen N := (isOpen_lt (hform _ _) continuous_const).inter
      ((isOpen_lt continuous_const (hform _ _)).inter (isOpen_lt continuous_const (hform _ _)))
    have hNw : N ⊆ B.window := fun v hv =>
      B.pants_subset_window ⟨hv.1.le, hv.2.1.le, hv.2.2.le⟩
    have hzN : z ∈ N := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [roundForm_eq, him] <;> nlinarith
    obtain ⟨u, ⟨v, hv, rfl⟩, hu⟩ := mem_closure_iff_nhds.1 hxcl _
      ((B.isDisc.isOpen_image hNo (hNw.trans B.window_subset)).mem_nhds ⟨z, hzN, rfl⟩)
    have hvE : v ∈ E := ⟨hv.1.le, hv.2.1, hv.2.2, fun h => connectedComponentIn_subset _ _ hu
      (Or.inr ⟨v, (mem_segment_iff B).2 (and_comm.1 h), rfl⟩)⟩
    rw [show P = connectedComponentIn O (B.chart v) from connectedComponentIn_eq hu]
    exact hEc.subset_connectedComponentIn ⟨v, hvE, rfl⟩ hEO
  -- so the component of `q` holds `w`
  have hwD : w ∈ D := by
    rcases key q hqO (mem_connectedComponentIn hq) with h | h
    · exact h hwC
    rcases key w hwO hwC with h' | h'
    · exact (connectedComponentIn_eq (h' (mem_connectedComponentIn hq))).subset
        (mem_connectedComponentIn hwO)
    obtain ⟨v, hv⟩ : E.Nonempty := by
      refine ⟨(B.shape.outLeft : ℂ), ?_⟩
      have := B.shape.outLeft_lt
      have := B.shape.old_lt
      have := B.shape.oldRight_lt
      have := B.shape.kept_lt
      refine ⟨?_, ?_, ?_, fun h => ?_⟩
      · simp [roundForm_eq]
      · rw [roundForm_eq]; simp; nlinarith
      · rw [roundForm_eq]; simp; nlinarith
      · simp at h; linarith [h.1]
    exact ((connectedComponentIn_eq (h' ⟨v, hv, rfl⟩)).trans
      (connectedComponentIn_eq (h ⟨v, hv, rfl⟩)).symm).subset (mem_connectedComponentIn hwO)
  obtain ⟨γ, hγ⟩ : JoinedIn D q w :=
    ((hOo.connectedComponentIn.isConnected_iff_isPathConnected).1
      (isConnected_connectedComponentIn_iff.2 hqO)).joinedIn _ (mem_connectedComponentIn hqO) _ hwD
  exact ⟨range γ, isCompact_range γ.continuous, isPreconnected_range γ.continuous,
    ⟨0, γ.source⟩, ⟨w, ⟨1, γ.target⟩, hKwin hwK⟩,
    disjoint_left.2 fun u ⟨t, ht⟩ h => connectedComponentIn_subset _ _ (hγ t) (ht ▸ h)⟩

end FloerTheory.Slide

end
