import Canon.Lemmas.FloerApplications.Signs.Slide.RectanglePicture
import Canon.Lemmas.FloerTheory.Invariance.Slide.ArcComplement
import Canon.Lemmas.FloerTheory.Invariance.Slide.PairBoundary
import Canon.Lemmas.FloerAnalysis.NICE.ModelDomain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Slide.StraightRectangle

/-!
# The classes of the pairs of a thin slide

Two crossings of the circles `a` with the kept circle span a rectangle between the moved kept
circle and its copy.  From the pair with the copy at the lower level to the pair with the copy at
the higher one it is a square of index one without flat domains below.  Its boundary is near the
circles before the slide and the arc, so it vanishes at given points off both, which leave the
window without crossing it, and at the avoided set.  So it gives both the unit of multiplicity
zero on the pair and the class that steps over it (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Section 9.2).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Slide.exists_pairClasses`: the classes.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

open FloerAnalysis.HS FloerAnalysis.Isotopy SymmetricProductSpace FarFloer.Signs
  FurtherProofs.DInvariant.FarFloer.Signs

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Slide

open _root_.FloerTheory.Slide

open FurtherProofs.DInvariant

/-- **A set that leaves a closed disc without meeting its boundary misses the open one.** -/
theorem notMem_image_of_escape {S : Type*} [TopologicalSpace S] [T2Space S] {φ : ℂ → S}
    {A E : Set ℂ} (hA : IsOpen (φ '' A)) (hE : IsCompact E) (hφ : ContinuousOn φ E) (hAE : A ⊆ E)
    {Γ : Set S} (hΓ : IsPreconnected Γ) (hbd : Disjoint (φ '' (E \ A)) Γ)
    (hout : ∃ w ∈ Γ, w ∉ φ '' E) {q : S} (hq : q ∈ Γ) : q ∉ φ '' A := by
  intro hqA
  obtain ⟨w, hw, hwE⟩ := hout
  refine hwE (image_mono hAE (hΓ.subset_left_of_subset_union hA
    (hE.image_of_continuousOn hφ).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono hAE)) ?_ ⟨q, hq, hqA⟩ hw))
  intro u hu
  by_cases h : u ∈ φ '' E
  · obtain ⟨z, hz, rfl⟩ := h
    by_cases hzA : z ∈ A
    · exact Or.inl ⟨z, hzA, rfl⟩
    · exact absurd hu (disjoint_left.1 hbd ⟨z, ⟨hz, hzA⟩, rfl⟩)
  · exact Or.inr h

/-- **The classes of the pairs of a thin slide.**  Levels order the crossings with the kept circle;
within small neighbourhoods the pair at two levels bounds a square of index one, without flat
domains below, that vanishes at the avoided set and at given points off the circles before the
slide and the arc. -/
theorem exists_pairClasses {D : PointedDiagram} {K : Set D.Surface}
    (B : SlideFrame D.Surface D.d K) {a : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (hcore : IsDiagramFamily D B.coreCurve)
    (hab : Crosses a B.coreCurve)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
      (circleSet a)) (hwK : range D.w ⊆ K) {Q : Set D.Surface} (hQ : Q.Finite)
    (hQc : ∀ y ∈ Q, ∀ l, y ∉ range (B.coreCurve l))
    (hQarc : Disjoint Q (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)) :
    ∃ (lev : D.Surface → ℝ) (N : D.Surface → Set D.Surface),
      (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) ∧
      InjOn lev (circleSet a ∩ range (B.coreCurve B.kept)) ∧
      ∃ ν₀ > 0, ∀ ν ∈ Ioo 0 ν₀, ∀ᶠ η in 𝓝[>] (0 : ℝ),
        ∀ (Kw : Set D.Surface) (circ : D.Surface → Fin D.d) (lo hi : D.Surface → ℝ)
          (T T' : D.Surface → D.Surface),
          IsThinTranslates B ν η a Kw circ lo hi N T T' →
          ∀ (hc : IsDiagramFamily D (thinFamily B ν η)) (hac : Crosses a (thinFamily B ν η))
            (pos : Fin D.d → D.Surface) (j₀ j₁ : Fin D.d), j₀ ≠ j₁ →
            pos j₀ ∈ circleSet a ∩ range (B.coreCurve B.kept) →
            pos j₁ ∈ circleSet a ∩ range (B.coreCurve B.kept) → lev (pos j₀) < lev (pos j₁) →
            ∀ y y' : (withCircles ha hc hac).Generator,
              y.1 = mk (update (T ∘ pos) j₀ (T' (pos j₀))) →
              y'.1 = mk (update (T ∘ pos) j₁ (T' (pos j₁))) →
              ∃ (β : WhitneyClass (torus (range ∘ a)) (torus (range ∘ thinFamily B ν η)) y.1 y'.1)
                (g : D.Surface → ℤ),
                IsDomain (range ∘ a) (range ∘ thinFamily B ν η) β g ∧
                IsMaslovIndex (range ∘ a) (range ∘ thinFamily B ν η) β 1 ∧
                (∀ p ∈ K ∪ Q, g p = 0) ∧
                Cells.HasNoFlatDomainsBelow (withCircles ha hc hac) g ∧
                IsPolygonDomain (range ∘ a) (range ∘ thinFamily B ν η) 2 y.1 y'.1 g := by
  classical
  have ha' : IsCurveFamily a := Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint
  have hb' : IsCurveFamily B.coreCurve :=
    Diag.isCurveFamily_of_isSmoothEmbedding hcore.isSmoothEmbedding hcore.disjoint
  -- the points leave the window off the circles and the arc
  have hesc := fun y (hy : y ∈ Q) => exists_escape B (fun p hp => by
    obtain ⟨k, hk, -⟩ := hcore.component p hp
    exact ⟨_, hwK ⟨k, rfl⟩, hk⟩) (q := y)
    (fun h => let ⟨l, hl⟩ := mem_iUnion.1 h; hQc y hy l hl) (disjoint_left.1 hQarc hy)
  choose! Γ hΓc hΓp hΓy hΓw hΓd using hesc
  set G := (⋃ y ∈ Q, Γ y)ᶜ
  have hG : IsOpen G := (hQ.isCompact_biUnion fun y hy => hΓc y hy).isClosed.isOpen_compl
  have hGmem : ∀ {u}, u ∈ circleSet B.coreCurve ∪
      B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft → u ∈ G := fun hu h => by
    obtain ⟨y, hy, hyu⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hΓd y hy) hyu hu
  set Z := circleSet a ∩ range (B.coreCurve B.kept)
  have hkwin : range (B.coreCurve B.kept) ⊆ B.chart '' B.window := by
    obtain ⟨hδ, b1, b2, b3, b4, b5⟩ := widthBounds B
    simp only [oldWidth, keptWidth] at b1 b2
    rw [(range_coreCurve_round (B := B)).2, ← range_roundCurve B.shape.kept_lt]
    exact image_mono (B.range_roundCurve_subset_window B.shape.kept_lt
      (Or.inl (Or.inr ⟨by linarith, by linarith⟩)) (Or.inr ⟨by linarith, by linarith⟩))
  have hZc : Z ⊆ circleSet a ∩ circleSet B.coreCurve := fun p hp =>
    ⟨hp.1, mem_iUnion.2 ⟨_, hp.2⟩⟩
  obtain ⟨O, hO, hshort⟩ := exists_sideNhds ha' ((finite_curves_inter ha' hb' hab).subset hZc)
    (hG.inter (B.isDisc.isOpen_image B.isOpen_window B.window_subset))
    fun p hp => ⟨hGmem (Or.inl (hZc hp).2), hkwin hp.2⟩
  obtain ⟨lev, N₀, hN₀, hinj, ν₁, hν₁, hpicture⟩ := exists_rectanglePicture B
    ha' ha.isSmoothEmbedding hab haA
  obtain ⟨ν₂, hν₂, hthin⟩ := exists_thin_subset B hG
    (fun u hu => hGmem (Or.inl (mem_iUnion.2 ⟨_, hu⟩)))
    (fun u hu => hGmem (Or.inl (mem_iUnion.2 ⟨_, hu⟩))) fun u hu => hGmem (Or.inr hu)
  refine ⟨lev, fun p => N₀ p ∩ if p ∈ Z then O p else univ, fun p hp => inter_mem (hN₀ p hp) ?_,
    hinj, min ν₁ ν₂, lt_min hν₁ hν₂, fun ν hν => ?_⟩
  · split_ifs with h
    exacts [hO p h, univ_mem]
  filter_upwards [hpicture ν ⟨hν.1, hν.2.trans_le (min_le_left _ _)⟩,
    hthin ν ⟨hν.1, hν.2.trans_le (min_le_right _ _)⟩] with
    η ⟨P, φ, β, L, hφ, hwin, hL, hlow, hupp, hends, hlev⟩ ⟨hGk, hGs⟩
  intro Kw circ lo hi T T' H hc hac pos j₀ j₁ hne h₀ h₁ hlt y y' hy hy'
  have H₀ := H.mono (W' := N₀) fun p => inter_subset_left
  obtain ⟨hl₀, hT₀⟩ := hlev _ h₀
  obtain ⟨hl₁, hT₁⟩ := hlev _ h₁
  obtain ⟨hT₀, hT₀'⟩ := hT₀ _ _ _ _ T T' H₀
  obtain ⟨hT₁, hT₁'⟩ := hT₁ _ _ _ _ T T' H₀
  have hIcc : ∀ x ∈ Icc (lev (pos j₀)) (lev (pos j₁)), x ∈ Ioo (-β) β := fun x hx =>
    ⟨(hL _ hl₀).1.trans_le hx.1, hx.2.trans_lt (hL _ hl₁).2⟩
  have hbox : Icc (lev (pos j₀)) (lev (pos j₁)) ×ℂ Icc (0 : ℝ) 1 ⊆
      Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2 := fun w hw =>
    ⟨hIcc _ hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  -- the verticals at the ends are short
  have hnear : ∀ p ∈ Z, T p ∈ O p ∧ T' p ∈ O p := fun p hp => by
    have h := (H.near p (hZc hp)).1
    have h' := (H.near' p hp).1
    simp only [mem_inter_iff, if_pos hp] at h h'
    exact ⟨h.2, h'.2⟩
  have hvert : ∀ p ∈ Z, ∀ z : ℂ, z.re = lev p → z.im ∈ Icc (0 : ℝ) 1 → φ z ∈ G := by
    intro p hp z hzre hzim
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
    obtain ⟨θ, ε, hOa, hGw, hfar⟩ := hshort p hp i hi
    obtain ⟨hlp, hTp⟩ := hlev p hp
    obtain ⟨hTp, hTp'⟩ := hTp _ _ _ _ T T' H₀
    have hsub := vertical_subset_shortArc P ha' H hφ hwin hlow hupp (fun x hx => (hends x hx).1)
      (hL _ hlp) hlp hp hTp hTp' (hOa ⟨(hnear p hp).1, ((H.near p (hZc hp)).2 i).1 hi⟩)
      (hOa ⟨(hnear p hp).2, ((H.near' p hp).2 i).1 hi⟩) (hGw.trans inter_subset_right)
      fun q hq hqp h => disjoint_left.1 (hfar q hq hqp) h (hnear q hq).1
    exact (hGw (hsub ⟨z.im, hzim, congrArg φ (by apply Complex.ext <;> simp [hzre])⟩)).1
  have P' : IsStraightRectangle (withCircles ha hc hac).lower (withCircles ha hc hac).upper φ
      (Ioo (-β) β ×ℂ Ioo (-1 : ℝ) 2) L (lev (pos j₀)) (lev (pos j₁)) B.kept B.slid :=
    ⟨hφ, hbox, hl₀, hl₁, hlt, hlow, hupp, fun x hx => (hends x (hIcc x hx)).1,
      fun x hx => (hends x (hIcc x hx)).2, B.kept_ne⟩
  set R₀ := ((Finset.univ.erase j₀).erase j₁).val.map (T ∘ pos) with hR₀
  have hpts : ∀ (i j : Fin D.d) (q : D.Surface), i ≠ j →
      points (mk (update (T ∘ pos) i q)) =
        T (pos j) ::ₘ q ::ₘ ((Finset.univ.erase i).erase j).val.map (T ∘ pos) := fun i j q h => by
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ j⟩
    rw [NICE.points_mk_update, Multiset.cons_swap, Finset.erase_val (Finset.univ.erase i) j,
      ← comp_apply (f := T) (g := pos), ← Multiset.map_cons,
      Multiset.cons_erase (Finset.mem_def.1 hj)]
  have hpy : points y.1 = φ (lev (pos j₁) : ℂ) ::ₘ φ ((lev (pos j₀) : ℂ) + Complex.I) ::ₘ R₀ := by
    rw [hy, hpts _ _ _ hne, hT₁, hT₀']
  have hpy' :
      points y'.1 = φ (lev (pos j₀) : ℂ) ::ₘ φ ((lev (pos j₁) : ℂ) + Complex.I) ::ₘ R₀ := by
    rw [hy', hpts _ _ _ hne.symm, Finset.erase_right_comm, hT₀, hT₁']
  obtain ⟨⟨ψ, hψ, hμ⟩, hpoly⟩ := P'.exists_class_one hpy hpy'
  refine ⟨ψ, _, hψ, hμ, fun p hp => indicator_of_notMem ?_ _, P'.hasNoFlatDomainsBelow, hpoly⟩
  set A := Ioo (lev (pos j₀)) (lev (pos j₁)) ×ℂ Ioo (0 : ℝ) 1
  set E := Icc (lev (pos j₀)) (lev (pos j₁)) ×ℂ Icc (0 : ℝ) 1
  have hAE : A ⊆ E := fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
  have hEwin : φ '' E ⊆ B.chart '' B.window := (hwin.mono hbox subset_rfl).image_subset
  rcases hp with hp | hp
  · exact fun h => disjoint_left.1 B.disjoint_avoid (hEwin (image_mono hAE h)) hp
  have hΓG : ∀ u ∈ Γ p, u ∉ G := fun u hu h => h (mem_biUnion hp hu)
  refine notMem_image_of_escape (hφ.isOpen_image (isOpen_Ioo.reProdIm isOpen_Ioo) (hAE.trans hbox))
    (isCompact_Icc.reProdIm isCompact_Icc) (hφ.contMDiffOn.continuousOn.mono hbox) hAE (hΓp p hp)
    (disjoint_left.2 ?_) (Exists.imp (fun w hw => ⟨hw.1, fun h => hw.2 (hEwin h)⟩) (hΓw p hp))
    (hΓy p hp)
  rintro _ ⟨z, ⟨hzE, hzA⟩, rfl⟩ hzΓ
  refine hΓG _ hzΓ ?_
  rcases hzE.1.1.eq_or_lt with e | hx₀
  · exact hvert _ h₀ z e.symm hzE.2
  rcases hzE.1.2.eq_or_lt with e | hx₁
  · exact hvert _ h₁ z e hzE.2
  obtain ⟨hk, hs⟩ := hends z.re (hIcc _ hzE.1)
  rcases hzE.2.1.eq_or_lt with e | hy₀
  · exact hGk (by rwa [show z = (z.re : ℂ) from Complex.ext rfl (by simp [← e])])
  rcases hzE.2.2.eq_or_lt with e | hy₁
  · exact hGs (by rwa [show z = (z.re : ℂ) + Complex.I from Complex.ext (by simp) (by simp [e])])
  exact absurd ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩ hzA

end FurtherProofs.DInvariant.FloerTheory.Slide

end
