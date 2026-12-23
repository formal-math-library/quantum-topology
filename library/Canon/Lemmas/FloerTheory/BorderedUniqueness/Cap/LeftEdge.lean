/-
The part of the glued surface beyond the left piece is connected off the capped left circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.NeckBands
import Canon.Lemmas.FloerAnalysis.ISO.BandModel

/-!
# Beyond the left piece

The left outside is the left piece outside the open disc of radius `1/2`.  Beyond it and off the
circles of a capped left piece the glued surface is connected and holds the basepoint.  So near a
closed set there every region of some of these circles, or of their translates by small
waves, with circles in the left outside holds the basepoint.  A compact part of the left core has
the left outside, so the left upper circles, in its interior.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.isPreconnected_beyond_left`: the connectedness.
* `FloerTheory.BorderedUniqueness.Cap.exists_compact_leftOutside`: the compact part.
* `FloerTheory.BorderedUniqueness.Cap.eventually_basepoint_mem_beyond`: some of these circles.
* `FloerTheory.BorderedUniqueness.Cap.IsNeckBands.eventually_basepoint_mem_translate`: translates.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function HeegaardFloer FloerAnalysis Manifold3 BorderedFloer
open BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Bands

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] [CompactSpace S]
  {n : Type*} {G : n → ℝ × ℝ → S} {B : Set S} {κ : Type*} [Finite κ]

/-- **Regions off translates.**  Where an open set less some cores is connected, the points of a
closed subset off small translates of the cores are joined to a given point in the open set. -/
theorem eventually_mem_connectedComponentIn_bandCurve (hG : Isotopy.IsBandFamily B G) (f : κ → n)
    {O E : Set S} (hO : IsOpen O) (hE : IsClosed E) (hEO : E ⊆ O)
    (hconn : IsPreconnected (O \ ⋃ k, range fun s => G (f k) (s, 0)))
    {b : S} (hb : b ∈ O \ ⋃ k, range fun s => G (f k) (s, 0)) :
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ q ∈ E, q ∉ circleSet (fun k => Isotopy.bandCurve G v (f k)) →
      b ∈ connectedComponentIn (O \ circleSet fun k => Isotopy.bandCurve G v (f k)) q := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have hc : ∀ k, Continuous (G k) := fun k => (hG.isBand k).contMDiff.continuous
  have hB := hG.isBandSystem
  set A := ⋃ k, range fun s => G (f k) (s, 0) with hA
  set P : ℝ → Set S := fun δ => ⋃ k, G (f k) '' (Icc 0 (2 * π) ×ˢ Icc (-δ) δ)
  set R : ℝ → Set S := fun δ => connectedComponentIn (O \ P δ) b
  -- a compact set off the cores is off the thin bands
  have hmiss : ∀ Z : Set S, IsClosed Z → Disjoint Z A → ∀ᶠ δ in 𝓝[>] (0 : ℝ), Disjoint Z (P δ) := by
    intro Z hZ hZA
    have hev : ∀ k, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        Disjoint Z (G (f k) '' (Icc 0 (2 * π) ×ˢ Icc (-δ) δ)) := fun k => by
      obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.1 <|
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).eventually_forall_of_forall_eventually
          (x₀ := (0 : ℝ)) (P := fun t s => G (f k) (s, t) ∉ Z) fun s _ =>
          ((hc (f k)).comp continuous_swap).continuousAt.preimage_mem_nhds
            (hZ.isOpen_compl.mem_nhds fun h =>
              disjoint_left.1 hZA h (mem_iUnion.2 ⟨k, s, rfl⟩))
      filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
      refine disjoint_right.2 ?_
      rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      exact hsub (by simpa [Real.dist_eq] using (abs_le.2 ht).trans_lt hδ.2) s hs
    exact (eventually_all.2 hev).mono fun δ h => disjoint_iUnion_right.2 h
  have hAc : IsClosed A := isClosed_iUnion_of_finite fun k => by
    have hp : Periodic (fun s => G (f k) (s, 0)) (2 * π) := hB.periodic (f k) 0
    rw [← hp.image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image ((hc (f k)).comp (continuous_id.prodMk continuous_const))).isClosed
  -- a compact set off the cores is in the region of `b` off the thin bands
  have hexh : ∀ Z : Set S, IsCompact Z → Z ⊆ O \ A → ∀ᶠ δ in 𝓝[>] (0 : ℝ), Z ⊆ R δ := by
    have hnhd : ∀ p ∈ O \ A, ∃ W, IsOpen W ∧ p ∈ W ∧ IsPreconnected W ∧
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), W ⊆ O \ P δ := fun p hp => by
      obtain ⟨Y, hY, hpY, hYs⟩ := exists_compact_subset (hO.sdiff hAc) hp
      refine ⟨connectedComponentIn (interior Y) p, isOpen_interior.connectedComponentIn,
        mem_connectedComponentIn hpY, isPreconnected_connectedComponentIn, ?_⟩
      filter_upwards [hmiss Y hY.isClosed (disjoint_left.2 fun x hx => (hYs hx).2)] with δ hδ x hx
      have hxY := interior_subset (connectedComponentIn_subset _ _ hx)
      exact ⟨(hYs hxY).1, disjoint_left.1 hδ hxY⟩
    choose! W hWo hpW hWc hW using hnhd
    have hstep : ∀ p ∈ O \ A, ∀ y ∈ W p, (∀ᶠ δ in 𝓝[>] (0 : ℝ), y ∈ R δ) →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), W p ⊆ R δ := fun p hp y hy h => by
      filter_upwards [h, hW p hp] with δ hyδ hWδ
      rw [show R δ = _ from connectedComponentIn_eq hyδ]
      exact (hWc p hp).subset_connectedComponentIn hy hWδ
    set u := ⋃ p ∈ {p ∈ O \ A | ∀ᶠ δ in 𝓝[>] (0 : ℝ), p ∈ R δ}, W p with hu
    set w := ⋃ p ∈ {p ∈ O \ A | ¬ ∀ᶠ δ in 𝓝[>] (0 : ℝ), p ∈ R δ}, W p with hw
    have hbu : ∀ᶠ δ in 𝓝[>] (0 : ℝ), b ∈ R δ := by
      filter_upwards [hmiss {b} isClosed_singleton (disjoint_singleton_left.2 hb.2)] with δ hδ
      exact mem_connectedComponentIn ⟨hb.1, disjoint_left.1 hδ rfl⟩
    have hsub : O \ A ⊆ u := hconn.subset_left_of_subset_union
      (show IsOpen u from isOpen_biUnion fun p hp => hWo p hp.1)
      (show IsOpen w from isOpen_biUnion fun p hp => hWo p hp.1)
      (disjoint_left.2 fun y hyu hyw => by
        obtain ⟨p, ⟨hp, hpR⟩, hyp⟩ := mem_iUnion₂.1 hyu
        obtain ⟨q, ⟨hq, hqR⟩, hyq⟩ := mem_iUnion₂.1 hyw
        exact hqR ((hstep q hq y hyq ((hstep p hp p (hpW p hp) hpR).mono fun δ h => h hyp)).mono
          fun δ h => h (hpW q hq)))
      (fun p hp => by
        by_cases h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), p ∈ R δ
        · exact Or.inl (mem_biUnion ⟨hp, h⟩ (hpW p hp))
        · exact Or.inr (mem_biUnion ⟨hp, h⟩ (hpW p hp)))
      ⟨b, hb, mem_biUnion ⟨hb, hbu⟩ (hpW b hb)⟩
    intro Z hZ hZs
    obtain ⟨t, ht, hZt⟩ := hZ.elim_nhds_subcover W fun p hp =>
      (hWo p (hZs hp)).mem_nhds (hpW p (hZs hp))
    have hall : ∀ p ∈ O \ A, ∀ᶠ δ in 𝓝[>] (0 : ℝ), W p ⊆ R δ := fun p hp => by
      obtain ⟨q, ⟨hq, hqR⟩, hpq⟩ := mem_iUnion₂.1 (hsub hp)
      exact hstep p hp p (hpW p hp) ((hstep q hq q (hpW q hq) hqR).mono fun δ h => h hpq)
    exact ((eventually_all_finset t).2 fun p hp => hall p (hZs (ht p hp))).mono fun δ h =>
      hZt.trans (iUnion₂_subset h)
  -- short fibres through `E` stay in a compact part of the open set
  obtain ⟨E', hE', hEE', hE'O⟩ := exists_compact_between hE.isCompact hO hEO
  obtain ⟨δ, ⟨hδ, hδ1⟩, hfib⟩ : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ k, ∀ s ∈ Icc 0 (2 * π),
      (∀ t ∈ Icc (-δ) δ, G (f k) (s, t) ∈ E') ∨ ∀ t ∈ Icc (-δ) δ, G (f k) (s, t) ∉ E := by
    have hev : ∀ k, ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s ∈ Icc 0 (2 * π),
        (∀ t ∈ Icc (-δ) δ, G (f k) (s, t) ∈ E') ∨ ∀ t ∈ Icc (-δ) δ, G (f k) (s, t) ∉ E := by
      refine fun k => isCompact_Icc.eventually_forall_of_forall_eventually fun s₀ _ => ?_
      have hbox : ∀ V : Set S, IsOpen V → G (f k) (s₀, 0) ∈ V →
          ∀ᶠ z : ℝ × ℝ in 𝓝 (0, s₀), ∀ t ∈ Icc (-z.1) z.1, G (f k) (z.2, t) ∈ V := by
        intro V hV h
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hV.preimage (hc (f k))) _ h
        filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), s₀) hr] with z hz t ht
        rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hz
        refine hball (mem_ball.2 ?_)
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq t 0, sub_zero]
        exact ⟨hz.2, ((abs_le.2 ht).trans (le_abs_self _)).trans_lt hz.1⟩
      by_cases h : G (f k) (s₀, 0) ∈ interior E'
      · exact (hbox _ isOpen_interior h).mono fun z hz =>
          Or.inl fun t ht => interior_subset (hz t ht)
      · exact (hbox _ hE.isOpen_compl fun hs => h (hEE' hs)).mono fun z hz => Or.inr hz
    obtain ⟨δ, hδ, h⟩ := (Eventually.and
      (Ioo_mem_nhdsGT one_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 1)
      ((eventually_all.2 hev).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨δ, hδ, h⟩
  set U := ⋃ k, G (f k) '' (univ ×ˢ Ioo (-δ) δ) with hU
  have hUo : IsOpen U := isOpen_iUnion fun k => hB.isOpen_image _ _ (isOpen_univ.prod isOpen_Ioo)
    (prod_mono subset_rfl (Ioo_subset_Ioo (by linarith) hδ1.le))
  set Z := E \ U ∪ E' ∩ ⋃ k, G (f k) '' (Icc 0 (2 * π) ×ˢ ({-δ, δ} : Set ℝ))
  have hZ : IsCompact Z := (hE.inter hUo.isClosed_compl).isCompact.union
    (hE'.inter_right (isCompact_iUnion fun k =>
      (isCompact_Icc.prod (Set.toFinite _).isCompact).image (hc (f k))).isClosed)
  have hZs : Z ⊆ O \ A := by
    rintro p (⟨hp, hpU⟩ | ⟨hp, hpe⟩) <;> refine ⟨?_, fun h => ?_⟩
    · exact hEO hp
    · obtain ⟨k, s, rfl⟩ := mem_iUnion.1 h
      exact hpU (mem_iUnion.2 ⟨k, (s, 0), ⟨mem_univ _, neg_lt_zero.2 hδ, hδ⟩, rfl⟩)
    · exact hE'O hp
    · obtain ⟨k, ⟨s, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hpe
      obtain ⟨l, s', hs'⟩ := mem_iUnion.1 h
      have hta : |t| = δ := by
        rcases ht with rfl | rfl <;> simp [abs_of_pos hδ]
      have h2 := (hB.eq_of_apply_eq _ _ (s', 0) (s, t) ⟨mem_univ _, by norm_num⟩
        ⟨mem_univ _, abs_lt.1 (hta.trans_lt hδ1)⟩ hs').2.1
      simp only at h2
      rw [← h2, abs_zero] at hta
      exact hδ.ne hta
  obtain ⟨δ', ⟨hδ', hδ'δ⟩, hZR⟩ := (Eventually.and
    (Ioo_mem_nhdsGT hδ : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 δ) (hexh Z hZ hZs)).exists
  have hsmall : ∀ᶠ v : ℝ × ℝ in 𝓝 0, |v.1| + |v.2| < δ' :=
    (continuous_fst.abs.add continuous_snd.abs).continuousAt.eventually_lt continuousAt_const
      (by simpa using hδ')
  filter_upwards [hsmall] with v hv q hq hqv
  set C := circleSet fun k => Isotopy.bandCurve G v (f k) with hC
  have hwv : ∀ θ, |Isotopy.wave v θ| < δ' := fun θ => (Isotopy.abs_wave_le v θ).trans_lt hv
  have hCP : C ⊆ P δ' := by
    refine iUnion_subset fun k => ?_
    simp only [hG.range_bandCurve]
    rintro _ ⟨θ, rfl⟩
    obtain ⟨θ', hθ', he⟩ := (hB.periodic (f k) (Isotopy.wave v θ)).exists_mem_Ico₀ Real.two_pi_pos θ
    exact mem_iUnion.2
      ⟨k, (θ', _), ⟨Ico_subset_Icc_self hθ', abs_le.1 (hwv θ).le⟩, he.symm⟩
  have hRC : ∀ p ∈ Z, b ∈ connectedComponentIn (O \ C) p := fun p hp =>
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (hZR hp)
      ((connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right hCP))
      (mem_connectedComponentIn (show b ∈ O \ P δ' from by
        by_contra hbn
        exact (connectedComponentIn_eq_empty hbn ▸ hZR hp : p ∈ (∅ : Set S))))
  by_cases hqU : q ∈ U
  · obtain ⟨k, ⟨s₀, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hqU
    obtain ⟨s, hs, he⟩ := (hB.periodic (f k) t).exists_mem_Ico₀ Real.two_pi_pos s₀
    rw [he] at hq hqv ⊢
    rcases hfib k s (Ico_subset_Icc_self hs) with hin | hout
    swap
    · exact absurd hq (hout t (Ioo_subset_Icc_self ht))
    have hne : t ≠ Isotopy.wave v s := fun h =>
      hqv (mem_iUnion.2 ⟨k, (hG.range_bandCurve v (f k)).symm ▸
        ⟨s, show G (f k) (s, _) = _ by rw [← h]⟩⟩)
    have hoffC : ∀ u ∈ Icc (-δ) δ, u ≠ Isotopy.wave v s → G (f k) (s, u) ∈ O \ C := by
      intro u hu hne'
      refine ⟨hE'O (hin u hu), fun h => ?_⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 h
      obtain ⟨θ, hθ⟩ := (hG.range_bandCurve v (f l) ▸ hl)
      obtain ⟨-, h2, m, hm⟩ := hB.eq_of_apply_eq _ _ (θ, Isotopy.wave v θ) (s, u)
        ⟨mem_univ _, abs_lt.1 ((hwv θ).trans (hδ'δ.trans hδ1))⟩
        ⟨mem_univ _, by linarith [hu.1], by linarith [hu.2]⟩ hθ
      simp only at h2 hm
      rw [show θ = s + m * (2 * π) by linarith, (Isotopy.periodic_wave v).int_mul m s] at h2
      exact hne' h2.symm
    have hw' := abs_lt.1 ((hwv s).trans hδ'δ)
    obtain ⟨e, he', hseg⟩ : ∃ e ∈ ({-δ, δ} : Set ℝ),
        ∀ u ∈ uIcc t e, u ∈ Icc (-δ) δ ∧ u ≠ Isotopy.wave v s := by
      rcases hne.lt_or_gt with h | h
      · refine ⟨-δ, Or.inl rfl, fun u hu => ?_⟩
        rw [uIcc_of_ge ht.1.le] at hu
        exact ⟨⟨hu.1, hu.2.trans ht.2.le⟩, (hu.2.trans_lt h).ne⟩
      · refine ⟨δ, Or.inr rfl, fun u hu => ?_⟩
        rw [uIcc_of_le ht.2.le] at hu
        exact ⟨⟨ht.1.le.trans hu.1, hu.2⟩, (h.trans_le hu.1).ne'⟩
    have hZe : G (f k) (s, e) ∈ Z := Or.inr ⟨hin e (hseg e right_mem_uIcc).1,
      mem_iUnion.2 ⟨k, (s, e), ⟨Ico_subset_Icc_self hs, he'⟩, rfl⟩⟩
    have hpath : G (f k) (s, e) ∈ connectedComponentIn (O \ C) (G (f k) (s, t)) :=
      ((isPreconnected_uIcc (a := t) (b := e)).image (fun u => G (f k) (s, u))
      ((hc (f k)).comp (continuous_const.prodMk continuous_id)).continuousOn
      ).subset_connectedComponentIn ⟨t, left_mem_uIcc, rfl⟩
        (image_subset_iff.2 fun u hu => hoffC u (hseg u hu).1 (hseg u hu).2)
        ⟨e, right_mem_uIcc, rfl⟩
    rw [connectedComponentIn_eq hpath]
    exact hRC _ hZe
  · exact hRC q (Or.inl ⟨hq, hqU⟩)

end Bands

namespace Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W)

/-- The left piece outside the disc of radius `1/2` is closed. -/
theorem isClosed_leftOutside : IsClosed (left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ) :=
  (((L.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
      mem_endChart_target L ((mem_ball_zero_iff.1 hz).trans (by norm_num))).isClosed_compl.isCompact
    ).image_of_continuousOn ((left L H).continuousOn.mono fun _ hx => mem_piece L H hx)).isClosed

/-- Beyond the left outside is the right piece outside the closed disc of radius `1/8`. -/
theorem compl_leftOutside :
    (left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ)ᶜ =
      right L H '' (H.endChart.symm '' closedBall 0 (1 / 8))ᶜ := by
  refine subset_antisymm (fun p hp => ?_) ?_
  · rcases exists_outer_or_neck L H p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨r, hr, θ, -, rfl⟩
    · exact absurd ⟨x, hx, rfl⟩ hp
    · exact ⟨y, notMem_disc_of_ball (by norm_num) hy, rfl⟩
    rw [neckAt_eq_right_symm L H ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    have hn := norm_neckAt (θ := -θ) (show (0 : ℝ) ≤ 1 / (16 * r) from
      div_nonneg zero_le_one (by linarith [hr.1]))
    refine ⟨_, fun h => ?_, rfl⟩
    rw [symm_mem_disc_iff H (hn.trans_lt (by
      rw [div_lt_one (by linarith [hr.1])]; linarith [hr.1])) (by norm_num), hn,
      div_le_iff₀ (by linarith [hr.1])] at h
    linarith [hr.2]
  · rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, he⟩
    obtain ⟨z, hz, -, rfl, rfl⟩ := (left_eq_right_iff L H (mem_piece L H hx)
      (mem_right_of_notMem L H (by norm_num) hy)).1 he
    have h2 : 1 / 2 ≤ ‖z‖ := not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, rfl⟩
    refine hy ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
    linarith

variable (i : Fin 2)

/-- **Beyond the left outside** the surface is connected off some of the circles of the capped
left piece, and the basepoint is there. -/
theorem isPreconnected_beyond_left {A : Set (GluedSurface L H)}
    (hA : A ⊆ circleSet (leftLower L H i)) :
    IsPreconnected ((left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ)ᶜ \ A) ∧
      gluedBasepoint L H ∈ (left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ)ᶜ \ A := by
  set F := left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ
  have hlow : circleSet (leftLower L H i) ⊆ circleSet (lowerCircle L H) :=
    iUnion_subset fun k => subset_iUnion (fun a => range (lowerCircle L H a)) _
  have hbF : gluedBasepoint L H ∉ F := by
    rintro ⟨x, hx, he⟩
    exact hx ⟨_, mem_ball_zero_iff.2 ((norm_neckAt (by norm_num)).trans_lt (by norm_num)),
      ((left L H).injOn (mem_piece L H hx)
        (neckAt_mem L H ⟨by norm_num, by norm_num⟩) he).symm⟩
  have hbA : gluedBasepoint L H ∉ circleSet (leftLower L H i) := fun h =>
    (isPreconnected_compl_lowerCircle L H).2 (hlow h)
  have hmem : ∀ p ∈ Fᶜ \ circleSet (leftLower L H i),
      gluedBasepoint L H ∈ connectedComponentIn (circleSet (leftLower L H i) ∪ F)ᶜ p := fun p hp =>
    basepoint_mem_connectedComponentIn_left L H i (ρ := 1 / 8) ⟨le_rfl, by norm_num⟩
      ((compl_leftOutside L H) ▸ disjoint_compl_right) (compl_leftOutside L H ▸ hp.1)
      fun h => h.elim hp.2 hp.1
  have hset : (circleSet (leftLower L H i) ∪ F)ᶜ = Fᶜ \ circleSet (leftLower L H i) := by
    rw [compl_union, inter_comm, sdiff_eq]
  rw [hset] at hmem
  have hc : IsPreconnected (Fᶜ \ circleSet (leftLower L H i)) :=
    isPreconnected_of_forall (gluedBasepoint L H) fun p hp =>
      ⟨connectedComponentIn (Fᶜ \ circleSet (leftLower L H i)) p,
        connectedComponentIn_subset _ _, hmem p hp, mem_connectedComponentIn hp,
        isPreconnected_connectedComponentIn⟩
  refine ⟨hc.subset_closure (sdiff_subset_sdiff_right hA) fun q hq => ?_,
    hbF, fun h => hbA (hA h)⟩
  refine closure_mono (sdiff_subset_sdiff_right hlow) ?_
  exact (dense_compl_lower L H).open_subset_closure_inter
    (isClosed_leftOutside L H).isOpen_compl hq.1

omit i in
/-- A compact part of the left core inside its interior has the left outside, and so the left
upper circles, in its interior. -/
theorem exists_compact_leftOutside :
    ∃ C' : Set (GluedSurface L H), IsCompact C' ∧ C' ⊆ interior (leftCore L H) ∧
      left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ⊆ interior C' ∧
      circleSet (leftUpper L H) ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ := by
  have hopen : IsOpen (left L H '' (L.endChart.symm '' closedBall 0 (5 / 12))ᶜ) :=
    (left L H).isOpen_image_of_subset_source
      (isCompact_disc L (by norm_num)).isClosed.isOpen_compl
      fun x hx => mem_left_of_notMem L H (by norm_num) hx
  refine ⟨left L H '' (L.endChart.symm '' ball 0 (5 / 12))ᶜ,
    ((L.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
      mem_endChart_target L ((mem_ball_zero_iff.1 hz).trans (by norm_num))).isClosed_compl.isCompact
    ).image_of_continuousOn ((left L H).continuousOn.mono fun x hx =>
      mem_left_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hx)), ?_,
    Subset.trans (image_mono fun x hx => notMem_disc_of_ball (by norm_num) hx)
      (interior_maximal (image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall)))
        hopen), iUnion_subset fun l => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact left_mem_interior_leftCore L H (notMem_disc_of_ball (by norm_num) hx)
  · rintro _ ⟨s, rfl⟩
    exact ⟨L.beta l s, notMem_disc L (beta_notMem L l s) (ball_subset_ball (by norm_num)), rfl⟩

/-- **The regions of some circles of the capped left piece beyond the left outside** hold the
basepoint. -/
theorem eventually_basepoint_mem_beyond {A X : Set (GluedSurface L H)}
    (hA : A ⊆ circleSet (leftLower L H i))
    (hX : X ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ) {p : GluedSurface L H}
    (hp : p ∉ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ) :
    ∀ᶠ q in 𝓝 p, q ∉ A ∪ X →
      gluedBasepoint L H ∈ connectedComponentIn (A ∪ X)ᶜ q := by
  filter_upwards [(isClosed_leftOutside L H).isOpen_compl.mem_nhds hp] with q hq hqA
  obtain ⟨hc, hb⟩ := isPreconnected_beyond_left L H i hA
  have hsub : (left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ)ᶜ \ A ⊆ (A ∪ X)ᶜ :=
    fun x hx h => h.elim hx.2 fun h => hx.1 (hX h)
  exact hc.subset_connectedComponentIn ⟨hq, fun h => hqA (Or.inl h)⟩ hsub hb

namespace IsNeckBands

variable {L H} {K : Set (GluedSurface L H)}
  {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H} (hG : IsNeckBands L H K G)

include hG

/-- **The regions of small translates of the circles of the capped left piece beyond the left
outside** hold the basepoint. -/
theorem eventually_basepoint_mem_translate (i : Fin 2) {E : Set (GluedSurface L H)}
    (hE : IsClosed E) (hEO : Disjoint E (left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ))
    {X : Set (GluedSurface L H)}
    (hX : X ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ) :
    let f := fun l => (lowerIndex L H).symm (lowerPlace L H i (.inl l))
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ q ∈ E,
      q ∉ circleSet (fun l => Isotopy.bandCurve G v (f l)) ∪ X →
        gluedBasepoint L H ∈ connectedComponentIn
          (circleSet (fun l => Isotopy.bandCurve G v (f l)) ∪ X)ᶜ q := by
  intro f
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  obtain ⟨hc, hb⟩ := isPreconnected_beyond_left L H i (A := ⋃ l, range fun s => G (f l) (s, 0))
    (iUnion_mono fun l => ((hG.core (f l)).trans
      (by simp only [f, Equiv.apply_symm_apply]; rfl)).subset)
  filter_upwards [eventually_mem_connectedComponentIn_bandCurve hG.bands f
    (isClosed_leftOutside L H).isOpen_compl hE (disjoint_left.1 hEO) hc hb] with v hv q hq hqn
  refine connectedComponentIn_mono q ?_ (hv q hq fun h => hqn (Or.inl h))
  exact fun x hx h => h.elim hx.2 fun h => hx.1 (hX h)

end IsNeckBands

end Cap

end FloerTheory.BorderedUniqueness

end
