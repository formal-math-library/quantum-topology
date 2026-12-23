/-
Centres of twisted curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Centre
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.EndCharts

/-!
# Centres of twisted curves

The surface projection of a twisted curve has fixed boundary conditions, so it has centres as near
to it as wanted, and along a centre its reading is smooth up to the edges, real on them and decays
exponentially at the ends.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.exists_isCentre`: existence.
* `BorderedFloer.Isotopy.IsCentre.contDiffOn_reading`,
  `BorderedFloer.Isotopy.IsCentre.reading_real`,
  `BorderedFloer.Isotopy.IsCentre.exists_reading_bounds`: the reading of the curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ}

variable {V : Set H.Surface} {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- A puncture at the ends goes to a crossing. -/
theorem IsSimpleCurve.mem_crossing (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {q : X}
    (hq : q ∈ Pm ∪ Pp) : u q ∈ H.alphaSet ∧ u q ∈ H.betaSet := by
  rcases hq with hm | hp
  · have h1 := x.2.1 (h.asymptotic.1.2.subset (mem_image_of_mem u hm))
    exact ⟨h1.1.1, h1.2⟩
  · have h1 := y.2.1 (h.asymptotic.2.2.subset (mem_image_of_mem u hp))
    exact ⟨h1.1.1, h1.2⟩

/-- **Centres exist**, as near the curve as wanted, and equal to it except where both are in a
given neighbourhood `G` of the values at the punctures at the ends. -/
theorem IsSimpleCurve.exists_isCentre
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (C : SourceCover H.toAnalyticBorderedDiagram u v Pm Pp E r) (hr : r < 1)
    {W : Set (H.Surface × H.Surface)} (hW : IsOpen W) (hdiag : ∀ a, (a, a) ∈ W)
    {G : Set H.Surface} (hG : IsOpen G) (hGx : ∀ q ∈ Pm ∪ Pp, u q ∈ G) :
    ∃ u₀ : X → H.Surface, IsCentre C u₀ ∧ (∀ p, (u₀ p, u p) ∈ W) ∧
      ∀ p, u₀ =ᶠ[𝓝 p] u ∨ u p ∈ G ∧ u₀ p ∈ G := by
  classical
  have := h.source.1
  have := h.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  -- the compact part of the chart at the puncture, which the crossings avoid
  set L : Set H.Surface := H.endChart.symm '' closedBall 0 r
  have hrt : closedBall (0 : ℂ) r ⊆ H.endChart.target :=
    H.endChart_spec.2.2.1 ▸ closedBall_subset_ball hr
  have hL : IsClosed L := ((isCompact_closedBall _ _).image_of_continuousOn
    (H.endChart.continuousOn_symm.mono hrt)).isClosed
  -- the data at a puncture
  have hfin : (Pm ∪ Pp).Finite := h.punctures.1.subset subset_union_left
  obtain ⟨U, hU, hdisj⟩ := hfin.t2_separation
  have : LocallyCompactSpace X := inferInstance
  have key : ∀ q : ↥(Pm ∪ Pp), ∃ (b : OpenPartialHomeomorph H.Surface ℂ) (N t : Set X)
      (f : C^∞⟮𝓡∂ 2, X; 𝓘(ℝ), ℝ⟯) (ρ : ℝ), IsFlatChart H.toAnalyticBorderedDiagram b ∧
        Disjoint b.source L ∧
      (∀ a ∈ b.source, a ∈ H.alphaSet ↔ (b a).im = 0) ∧
      (∀ a ∈ b.source, a ∈ H.betaSet ↔ (b a).re = 0) ∧
      b.symm 0 = u q ∧ ball 0 ρ ⊆ b.target ∧
      (∀ z ∈ ball (0 : ℂ) ρ, ∀ z' ∈ ball (0 : ℂ) ρ, (b.symm z, b.symm z') ∈ W) ∧
      IsOpen N ∧ q.1 ∈ t ∧ IsClosed t ∧ t ⊆ N ∧ N ⊆ U q ∧
      MapsTo u N (b.source ∩ b ⁻¹' ball 0 ρ) ∧
      (∀ᶠ p in 𝓝 q.1, f p = 1) ∧ (∀ p ∉ t, f p = 0) ∧ (∀ p, f p ∈ Icc (0 : ℝ) 1) ∧
      b.source ⊆ G := by
    rintro ⟨q, hq⟩
    obtain ⟨hα, hβ⟩ := h.mem_crossing hq
    have hnot : u q ∉ H.endChart.source := by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hβ
      exact disjoint_left.1 (H.circle_spec.1 j).2 hj
    have hqL : u q ∈ Lᶜ := by
      rintro ⟨z, hz, he⟩
      exact hnot (he ▸ H.endChart.map_target (hrt hz))
    obtain ⟨b, hqb, hbL, hb⟩ := exists_isFlatChart
      (fun e => hnot (by rw [e]; exact H.endChart_spec.1)) (hL.isOpen_compl.inter hG)
      ⟨hqL, hGx q hq⟩
    have hα' := hb.alpha.resolve_left (not_disjoint_iff.2 ⟨_, hqb, hα⟩)
    have hβ' := hb.beta.resolve_left (not_disjoint_iff.2 ⟨_, hqb, hβ⟩)
    have hb0 : b (u q) = 0 := Complex.ext ((hβ' _ hqb).1 hβ) ((hα' _ hqb).1 hα)
    have h0 : (0 : ℂ) ∈ b.target := hb0 ▸ b.map_source hqb
    obtain ⟨ρ, hρ, hρW⟩ : ∃ ρ > 0, ball ((0 : ℂ), (0 : ℂ)) ρ ⊆
        b.target ×ˢ b.target ∩ (fun z => (b.symm z.1, b.symm z.2)) ⁻¹' W :=
      Metric.isOpen_iff.1 ((b.continuousOn_symm.prodMap b.continuousOn_symm).isOpen_inter_preimage
        (b.open_target.prod b.open_target) hW) _ ⟨⟨h0, h0⟩, hdiag _⟩
    rw [← ball_prod_same] at hρW
    have hN : IsOpen (U q ∩ u ⁻¹' (b.source ∩ b ⁻¹' ball 0 ρ)) := (hU q).2.inter
      ((b.isOpen_inter_preimage isOpen_ball).preimage h.continuous.1)
    obtain ⟨t, ht, hqt, htN⟩ := exists_compact_subset hN
      (show q ∈ U q ∩ u ⁻¹' (b.source ∩ b ⁻¹' ball 0 ρ) from
        ⟨(hU q).1, hqb, by simp [hb0, hρ]⟩)
    obtain ⟨f, hf1, hf0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (I := 𝓡∂ 2)
      (n := (⊤ : ℕ∞)) (isClosed_singleton (x := q)) (t := t) (singleton_subset_iff.2 hqt)
    exact ⟨b, _, t, f, ρ, hb, disjoint_left.2 fun a ha => (hbL ha).1, hα', hβ',
      hb0 ▸ b.left_inv hqb,
      fun z hz => (hρW (mk_mem_prod hz (mem_ball_self hρ))).1.1,
      fun z hz z' hz' => (hρW (mk_mem_prod hz hz')).2, hN, interior_subset hqt, ht.isClosed, htN,
      inter_subset_left, fun p hp => hp.2, by simpa using hf1, hf0, hf, fun a ha => (hbL ha).2⟩
  choose b N t f ρ hb hbL hα hβ hb0 hball hpairs hN hqt htc htN hNU huN hf1 hf0 hf hbG using key
  have : Finite ↥(Pm ∪ Pp) := hfin
  have huniq : ∀ {q q' : ↥(Pm ∪ Pp)} {p : X}, p ∈ N q → p ∈ N q' → q = q' := fun {q q' p} hp hp' =>
    by_contra fun hne => disjoint_left.1 (hdisj q.2 q'.2 fun e => hne (Subtype.ext e))
      (hNU q hp) (hNU q' hp')
  set g := fun (q : ↥(Pm ∪ Pp)) (p : X) => (b q).symm ((1 - f q p) • b q (u p))
  set u₀ : X → H.Surface := fun p => if hp : ∃ q, p ∈ N q then g hp.choose p else u p
  have hu₀ : ∀ q, EqOn u₀ (g q) (N q) := fun q p hp => by
    have he : ∃ q, p ∈ N q := ⟨q, hp⟩
    simp only [u₀, dif_pos he, huniq he.choose_spec hp]
  have hball' : ∀ q p, p ∈ N q → (1 - f q p) • b q (u p) ∈ ball (0 : ℂ) (ρ q) := fun q p hp => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (hf q p).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hf q p).1)).trans_lt
      (mem_ball_zero_iff.1 (huN q hp).2)
  have hgb : ∀ q p, p ∈ N q → g q p ∈ (b q).source ∧
      b q (g q p) = (1 - f q p) • b q (u p) := fun q p hp =>
    ⟨(b q).map_target (hball q (hball' q p hp)), (b q).right_inv (hball q (hball' q p hp))⟩
  have hoff : EqOn u₀ u (⋂ q, (t q)ᶜ) := fun p hp => by
    by_cases he : ∃ q, p ∈ N q
    · obtain ⟨q, hq⟩ := he
      simp [hu₀ q hq, g, hf0 q p (mem_iInter.1 hp q), (b q).left_inv (huN q hq).1]
    · exact dif_neg he
  have hT : IsOpen (⋂ q, (t q)ᶜ) := isOpen_iInter_of_finite fun q => (htc q).isOpen_compl
  have hcases : ∀ p, p ∈ (⋂ q, (t q)ᶜ) ∨ ∃ q, p ∈ N q := fun p =>
    or_iff_not_imp_left.2 fun hp => by
      simp only [mem_iInter, mem_compl_iff, not_forall, not_not] at hp
      exact hp.imp fun q hq => htN q hq
  have hnotE : ∀ q p, p ∈ N q → p ∉ E := fun q p hp hE =>
    (hb q).puncture_notMem ((h.eq_puncture_iff p).2 hE ▸ (huN q hp).1)
  refine ⟨u₀, ⟨?_, fun p hp => ?_, fun p => ?_, fun q hq => ?_, fun i hi p hp => ?_,
    fun p hp => ?_, fun p hp => ?_⟩, fun p => ?_, fun p => ?_⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    rcases hcases p with hp | ⟨q, hq⟩
    · exact h.continuous.1.continuousAt.congr
        (eventuallyEq_of_mem (hT.mem_nhds hp) hoff).symm
    · refine ContinuousAt.congr ?_ (eventuallyEq_of_mem ((hN q).mem_nhds hq) (hu₀ q)).symm
      exact ContinuousAt.comp (g := (b q).symm)
        ((b q).symm.continuousAt (hball q (hball' q p hq)))
        ((continuousAt_const.sub (f q).contMDiff.continuous.continuousAt).smul
          (((b q).continuousAt (huN q hq).1).comp h.continuous.1.continuousAt))
  · rcases hcases p with hpT | ⟨q, hq⟩
    · refine (h.contMDiffAt_surface hJ ?_).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hT.mem_nhds hpT) hoff)
      rintro (hp' | hp')
      · exact mem_iInter.1 hpT ⟨p, hp'⟩ (hqt ⟨p, hp'⟩)
      · exact hp hp'
    · refine ContMDiffAt.congr_of_eventuallyEq ?_
        (eventuallyEq_of_mem ((hN q).mem_nhds hq) (hu₀ q))
      by_cases hpq : p = q.1
      · refine (contMDiffAt_const (c := u q.1)).congr_of_eventuallyEq ?_
        rw [hpq]
        filter_upwards [hf1 q] with p' hp'
        simp [g, hp', hb0 q]
      · have hu : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ u p := h.contMDiffAt_surface hJ fun hp' =>
          hp'.elim (fun hP => hpq (congrArg Subtype.val
            (huniq (q := ⟨p, hP⟩) (htN _ (hqt ⟨p, hP⟩)) hq))) hp
        exact (((hb q).smooth_symm.contMDiffAt ((b q).open_target.mem_nhds
          (hball q (hball' q p hq)))).comp p ((contMDiffAt_const.sub
            (f q).contMDiff.contMDiffAt).smul (((hb q).smooth.contMDiffAt
              ((b q).open_source.mem_nhds (huN q hq).1)).comp p hu)))
  · rcases hcases p with hpT | ⟨q, hq⟩
    · rw [hoff hpT, h.eq_puncture_iff]
    · exact iff_of_false (fun he => (hb q).puncture_notMem
        (he ▸ hu₀ q hq ▸ (hgb q p hq).1)) (hnotE q p hq)
  · filter_upwards [(hN ⟨q, hq⟩).mem_nhds (htN _ (hqt ⟨q, hq⟩)), hf1 ⟨q, hq⟩] with p hp hp1
    simp [hu₀ _ hp, g, hp1, hb0]
  · refine hoff (mem_iInter.2 fun q hq => disjoint_left.1 (hbL q) (huN q (htN q hq)).1 ?_)
    obtain ⟨hs, hlt⟩ := C.image_east i hi hp
    exact ⟨_, mem_closedBall_zero_iff.2 (le_of_lt hlt), H.endChart.left_inv hs⟩
  · rcases hcases p with hpT | ⟨q, hq⟩
    · rwa [hoff hpT]
    · rw [hu₀ q hq]
      exact (hα q _ (hgb q p hq).1).2 (by
        simp [(hgb q p hq).2, (hα q _ (huN q hq).1).1 hp])
  · rcases hcases p with hpT | ⟨q, hq⟩
    · rwa [hoff hpT]
    · rw [hu₀ q hq]
      exact (hβ q _ (hgb q p hq).1).2 (by
        simp [(hgb q p hq).2, (hβ q _ (huN q hq).1).1 hp])
  · rcases hcases p with hpT | ⟨q, hq⟩
    · rw [hoff hpT]
      exact hdiag _
    · rw [hu₀ q hq]
      simpa [g, (b q).left_inv (huN q hq).1] using
        hpairs q _ (hball' q p hq) _ (huN q hq).2
  · exact (hcases p).imp (fun hpT => eventuallyEq_of_mem (hT.mem_nhds hpT) hoff)
      fun ⟨q, hq⟩ => ⟨hbG q (huN q hq).1, hu₀ q hq ▸ hbG q (hgb q p hq).1⟩

namespace IsCentre

variable {C : SourceCover H.toAnalyticBorderedDiagram u v Pm Pp E r} {u₀ : X → H.Surface}
  (hu₀ : IsCentre C u₀)
  {e : FlatSystem H.toAnalyticBorderedDiagram} {i : Fin C.size}
include hu₀

variable [BorderedRiemannSurface X]

variable (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
  (hnear : Disjoint (C.nbhd i) E → ∀ p ∈ C.nbhd i,
    u₀ p ∈ (C.readingChart i).source ∧ (u₀ p, u p) ∈ e.domain)
include h hnear

/-- **The reading of the curve is smooth up to the edges.** -/
theorem contDiffOn_reading
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ContDiffOn ℝ ∞
      (fun a => C.fibreReading e u₀ i ((C.chart i).invFun (toC a))
        (u ((C.chart i).invFun (toC a)))) (toC ⁻¹' (C.chart i).target) := by
  by_cases hi : Disjoint (C.nbhd i) E
  · refine hu₀.contDiffOn_reading_of h.isStripMap hi (fun p hp => h.contMDiffAt_surface hJ ?_)
      (hnear hi)
    exact fun hp' => hp'.elim ((C.source_eq i).subset hp).2
      (disjoint_left.1 hi ((C.source_eq i).subset hp).1)
  · exact (contDiffOn_const (c := (0 : Fin 1 → ℂ))).congr fun a ha =>
      hu₀.reading_east hi ((C.source_eq i).subset ((C.chart i).map_target' ha)).1

omit [BorderedRiemannSurface X] in
/-- **On the edges it is real.** -/
theorem reading_real {p : X} (hp : p ∈ (C.chart i).source) (hb : p ∈ (𝓡∂ 2).boundary X) :
    C.fibreReading e u₀ i p (u p) ∈ CR.realSubspace 1 := by
  obtain ⟨hpn, hpe⟩ := (C.source_eq i).subset hp
  by_cases hi : Disjoint (C.nbhd i) E
  · refine SourceCover.fibreReading_real hb hp (hnear hi p hpn).1 (hnear hi p hpn).2 ?_
    rcases h.boundary p ⟨hb, fun h' => h'.elim hpe (disjoint_left.1 hi hpn)⟩ with h1 | h1
    · exact .inl ⟨h1.1, hu₀.mem_alpha p h1.2, h1.2⟩
    · exact .inr ⟨h1.1, hu₀.mem_beta p h1.2, h1.2⟩
  · rw [hu₀.reading_east hi hpn]
    exact Submodule.zero_mem _

omit hnear in
/-- The bounds for the curve itself. -/
theorem exists_reading_bounds
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {q : X}
    (hq : q ∈ Pm ∪ Pp) (hqi : q ∈ C.nbhd i) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hhigh : ∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, R < ε * w.im →
      w ∈ (C.chart i).target ∧ (C.chart i).invFun w ∈ N) :
    let π := fun a : ℝ × ℝ => (C.chart i).invFun (toC a)
    let ξ := fun a => C.fibreReading e u₀ i (π a) (u (π a))
    ∃ R : ℝ, ∃ δ > 0, ∃ D : ℝ, ∀ a ∈ HeegaardFloer.strip, R < ε * a.2 →
      toC a ∈ (C.chart i).target ∧ u₀ (π a) = u q ∧ ‖ξ a‖ ≤ D * Real.exp (-δ * |a.2|) ∧
        ‖fderivWithin ℝ ξ HeegaardFloer.strip a‖ ≤ D * Real.exp (-δ * |a.2|) := by
  intro π ξ
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hi : Disjoint (C.nbhd i) E := disjoint_left.2 fun p hp hpE => by
    obtain rfl : p = q := C.puncture_single i ⟨.inr hpE, hp⟩ ⟨.inl hq, hqi⟩
    exact disjoint_left.1 h.punctures.2.2.2 hq hpE
  set b := C.readingChart i with hb
  have hflat : IsFlatChart H.toAnalyticBorderedDiagram b := C.isFlatChart_readingChart hi
  have hc : Disjoint (C.chart i).source (Pm ∪ Pp) := C.source_eq i ▸ disjoint_sdiff_left
  obtain ⟨hb0, ⟨R₁, δ, hδ, D, hD⟩, -⟩ := h.exists_reading_bounds hJ hq (C.chart i) hc
    (C.coord_eq i ⟨q, hqi, h.isStripMap.subset_boundary hq⟩) hε hhigh hflat
    (C.mapsTo_readingChart i hqi)
  obtain ⟨hs, -⟩ := h.reading_equation hJ (C.chart i) hc
    (b.mem_maximalAtlas_of_contMDiffOn hflat.smooth hflat.smooth_symm)
  refine hu₀.exists_reading_bounds_of hi hq hqi rfl h.continuous.1.continuousAt hb0 hhigh
    ⟨R₁, δ, hδ, D, fun a ha haR => ⟨(hD a ha haR).2.1, ?_, (hD a ha haR).2.2⟩⟩
  have hmem : ∀ a' ∈ HeegaardFloer.strip, R₁ < ε * a'.2 →
      toC a' ∈ (C.chart i).target ∧ π a' ∉ E ∧ u (π a') ∈ b.source := fun a' h1 h2 => by
    obtain ⟨h3, h4, -⟩ := hD a' h1 h2
    exact ⟨h3, disjoint_left.1 hi ((C.source_eq i).subset ((C.chart i).map_target' h3)).1, h4⟩
  refine ((hs a (hmem a ha haR)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin ?_
  exact mem_of_superset (inter_mem_nhdsWithin _
    ((isOpen_lt continuous_const (by fun_prop)).mem_nhds haR :
      {a' : ℝ × ℝ | R₁ < ε * a'.2} ∈ 𝓝 a)) fun a' ha' => hmem a' ha'.1 ha'.2

end IsCentre

end BorderedFloer.Isotopy
