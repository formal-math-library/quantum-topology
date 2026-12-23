/-
Capped pieces with translated lower circles are split pieces with the band cores.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Families
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.BandBlock
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.BandPush

/-!
# Translated capped pieces

The translate of the lower circles by a small wave of neck bands is pushed there along the fibres
of the bands, and the push moves nothing far.  So outside the right core the translated capped
piece has, as the capped piece, only the region of the basepoint, and with the upper circles it is
a split piece of the translated glued diagram with the band cores.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.IsNeckBands.exists_translate_baseRegion`: the region.
* `FloerTheory.BorderedUniqueness.Cap.IsNeckBands.isDiagramFamily_capped`: the translated circles of
  the capped piece.
* `FloerTheory.BorderedUniqueness.Cap.IsNeckBands.exists_isSplitPiece_translate`: the split piece.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Filter HeegaardFloer FloerAnalysis Manifold3 BorderedFloer
open BorderedFloer.Gluing FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_upper)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W)

variable {L H} in
/-- The translated lower circles of the capped piece of `i`. -/
abbrev translatedLower (G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H) (v : ℝ × ℝ)
    (i : Fin 2) (k : Fin H.genus) : Circle → GluedSurface L H :=
  FloerAnalysis.Isotopy.bandCurve G v ((lowerIndex L H).symm (cappedIndex L H i k))

/-- The left side outside the open disc of radius `5/32`, closed. -/
theorem isClosed_left_outside :
    IsClosed (left L H '' (L.endChart.symm '' ball 0 (5 / 32))ᶜ) :=
  (((L.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
      mem_endChart_target L ((mem_ball_zero_iff.1 hz).trans (by norm_num))).isClosed_compl.isCompact
    ).image_of_continuousOn ((left L H).continuousOn.mono fun x hx =>
      mem_left_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hx))).isClosed

/-- The upper circles of a capped piece miss that side. -/
theorem disjoint_upper_left_outside (i : Fin 2) :
    Disjoint (circleSet (cappedBased L H i).upper)
      (left L H '' (L.endChart.symm '' ball 0 (5 / 32))ᶜ) := by
  refine disjoint_left.2 ?_
  rintro p hp ⟨x, hx, rfl⟩
  obtain ⟨j, s, hs⟩ := mem_iUnion.1 hp
  exact right_ne_left L H (beta_notMem H j s)
    (mem_left_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hx)) hs.symm

/-- A point outside the interior of the right core is on the left outside the closed disc of
radius `5/32`. -/
theorem mem_left_outside_of_notMem {p : GluedSurface L H}
    (hp : p ∉ interior (rightCore L H)) :
    p ∈ left L H '' (L.endChart.symm '' closedBall 0 (5 / 32))ᶜ := by
  rcases exists_of_notMem_rightCore L H hp with ⟨x, hx, rfl⟩ | ⟨r, hr, θ, -, rfl⟩
  · exact ⟨x, notMem_disc_of_ball (by norm_num) hx, rfl⟩
  · have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
    refine ⟨_, fun h => ?_, rfl⟩
    rw [symm_mem_disc_iff L (hn.trans_lt (by linarith [hr.2])) (by norm_num), hn] at h
    linarith [hr.1]

namespace IsNeckBands

variable {L H} {K : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  (hG : IsNeckBands L H K G) (i : Fin 2)

include hG

/-- In the bands, near the points of a closed set there are only points of a given open set that
holds it. -/
theorem exists_margin {E O : Set (GluedSurface L H)} (hE : IsClosed E) (hO : IsOpen O)
    (hEO : E ⊆ O) :
    ∃ r > 0, ∀ k s t t', |t| ≤ 3 / 4 → G k (s, t) ∈ E → |t' - t| ≤ r → G k (s, t') ∈ O := by
  have hc : ∀ k, Continuous (G k) := fun k => (hG.bands.isBand k).contMDiff.continuous
  have h : ∀ k, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s t t', |t| ≤ 3 / 4 → G k (s, t) ∈ E → |t' - t| ≤ r →
      G k (s, t') ∈ O := fun k => by
    obtain ⟨r, hr, hsub⟩ := ((isCompact_Icc.prod isCompact_Icc).inter_right
      (hE.preimage (hc k))).exists_thickening_subset_open (hO.preimage (hc k))
        (show (Icc 0 (2 * π) ×ˢ Icc (-(3 / 4)) (3 / 4) ∩ G k ⁻¹' E : Set (ℝ × ℝ)) ⊆ G k ⁻¹' O from
          fun p hp => hEO hp.2)
    filter_upwards [Ioo_mem_nhdsGT hr] with r' hr' s t t' ht hst htt
    obtain ⟨θ, hθ, he⟩ := (hG.bands.isBandSystem.periodic k t).exists_mem_Ico₀ Real.two_pi_pos s
    obtain ⟨θ', hθ', he'⟩ :=
      (hG.bands.isBandSystem.periodic k t').exists_mem_Ico₀ Real.two_pi_pos s
    have hsame : G k (s, t') = G k (θ, t') := by
      obtain ⟨-, -, n, hn⟩ := hG.bands.isBandSystem.eq_of_apply_eq k k (s, t) (θ, t)
        ⟨mem_univ _, abs_lt.1 (ht.trans_lt (by norm_num))⟩
        ⟨mem_univ _, abs_lt.1 (ht.trans_lt (by norm_num))⟩ he
      rw [show s = θ + n * (2 * π) by simp only at hn; linarith]
      exact (hG.bands.isBandSystem.periodic k t').int_mul n θ
    rw [hsame]
    refine hsub (mem_thickening_iff.2 ⟨(θ, t), ⟨⟨Ico_subset_Icc_self hθ, abs_le.1 ht⟩,
      show G k (θ, t) ∈ E from he ▸ hst⟩, ?_⟩)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (by simpa using hr) (htt.trans_lt hr'.2)
  obtain ⟨r, hr, hpos⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists
  exact ⟨r, hpos, hr⟩

/-- **On the left a translated capped piece has only the region of the basepoint**: at a small
wave this holds on every given closed set outside the closed disc of radius `5/32` there. -/
theorem exists_translate_baseRegion_of_subset {E : Set (GluedSurface L H)} (hE : IsClosed E)
    (hEO : E ⊆ left L H '' (L.endChart.symm '' closedBall 0 (5 / 32))ᶜ) :
    ∃ τ₀ > 0, ∀ v : ℝ × ℝ, |v.1| + |v.2| < τ₀ → ∀ p ∈ E,
      p ∉ circleSet (translatedLower G v i) ∪ circleSet (cappedBased L H i).upper →
      gluedBasepoint L H ∈ connectedComponentIn
        (circleSet (translatedLower G v i) ∪ circleSet (cappedBased L H i).upper)ᶜ p := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  set O : Set (GluedSurface L H) := left L H '' (L.endChart.symm '' closedBall 0 (5 / 32))ᶜ
  have hO : IsOpen O := (left L H).isOpen_image_of_subset_source
    (isCompact_disc L (by norm_num)).isClosed.isOpen_compl
    fun x hx => mem_left_of_notMem L H (by norm_num) hx
  have hOsub : O ⊆ left L H '' (L.endChart.symm '' ball 0 (5 / 32))ᶜ :=
    image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall))
  have hup : IsClosed (circleSet (cappedBased L H i).upper) := isClosed_iUnion_of_finite
    fun j => (isCompact_range ((cappedBased L H i).isCurveFamily_upper.continuous j)).isClosed
  obtain ⟨r₁, hr₁, h₁⟩ := hG.exists_margin hE hO hEO
  obtain ⟨r₂, hr₂, h₂⟩ := hG.exists_margin hup (isClosed_left_outside L H).isOpen_compl
    (disjoint_upper_left_outside L H i).subset_compl_right
  refine ⟨min (min r₁ r₂) (1 / 8), by positivity, fun v hv p hpK hpC => ?_⟩
  simp only [lt_min_iff] at hv
  set φ : Fin (L.genus + H.genus) → ℝ × ℝ → ℝ :=
    fun _ q => q.2 + FloerAnalysis.Isotopy.wave v q.1 * max 0 (1 - 2 * |q.2|) with hφ
  have hw : ∀ s, |FloerAnalysis.Isotopy.wave v s| ≤ |v.1| + |v.2| :=
    FloerAnalysis.Isotopy.abs_wave_le v
  have hclose : ∀ k q, |φ k q - q.2| ≤ |v.1| + |v.2| := fun k q => by
    simp only [hφ, add_sub_cancel_left, abs_mul]
    refine le_trans ?_ (hw q.1)
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith [abs_nonneg q.2])
  have hfix : ∀ k q, 1 / 2 ≤ |q.2| → φ k q = q.2 := fun k q hq => by
    simp only [hφ, max_eq_left (show 1 - 2 * |q.2| ≤ 0 by linarith), mul_zero, add_zero]
  have hper : ∀ k t, Periodic (fun s => φ k (s, t)) (2 * π) := fun k t s => by
    simp only [hφ, FloerAnalysis.Isotopy.periodic_wave v s]
  have hφc : ∀ k, Continuous (φ k) := fun k =>
    continuous_snd.add (((FloerAnalysis.Isotopy.contDiff_wave v).continuous.comp continuous_fst).mul
      (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_snd.abs))))
  have hB := hG.bands.isBandSystem
  set Ψ := bandPush G φ
  have hΨ : Continuous Ψ := hB.continuous_bandPush hper hφc hfix
  have hΨapply : ∀ k q, q ∈ bandStrip → Ψ (G k q) = G k (q.1, φ k q) := fun k q hq =>
    hB.bandPush_apply hper hq
  -- a point of the capped piece that is pushed to `p`
  obtain ⟨q, hqp, hqO⟩ : ∃ q, Ψ q = p ∧ q ∈ O := by
    by_cases hband : ∃ k, ∃ a ∈ bandStrip, G k a = p
    · obtain ⟨k, ⟨s, u⟩, hu, rfl⟩ := hband
      obtain ⟨t, ht, htu⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
        ((hφc k).comp (continuous_const.prodMk continuous_id)).continuousOn
        (show u ∈ Icc (φ k (s, -1)) (φ k (s, 1)) by
          rw [hfix k (s, -1) (by norm_num), hfix k (s, 1) (by norm_num)]
          exact ⟨hu.2.1.le, hu.2.2.le⟩)
      simp only [Function.comp_apply, id_eq] at htu
      rcases le_or_gt (1 / 2) |t| with h | h
      · have he : t = u := (hfix k (s, t) h).symm.trans htu
        subst he
        exact ⟨_, by rw [hΨapply k _ hu, htu], hEO hpK⟩
      · have ht1 : ((s, t) : ℝ × ℝ) ∈ bandStrip :=
          ⟨mem_univ _, abs_lt.1 (h.trans (by norm_num))⟩
        have hd : |u - t| ≤ |v.1| + |v.2| := htu ▸ hclose k (s, t)
        refine ⟨G k (s, t), by rw [hΨapply k _ ht1, htu], h₁ k s u t ?_ hpK ?_⟩
        · linarith [abs_sub_abs_le_abs_sub u t]
        · rw [abs_sub_comm]
          linarith [hv.1.1]
    · push Not at hband
      exact ⟨p, bandPush_of_notMem φ hband, hEO hpK⟩
  -- what is pushed into the upper circles misses the side
  set X := Ψ ⁻¹' circleSet (cappedBased L H i).upper with hX
  have hXO : Disjoint X O := by
    refine disjoint_left.2 fun x hx hxO => ?_
    by_cases hband : ∃ k, ∃ a ∈ bandStrip, G k a = x
    · obtain ⟨k, ⟨s, t⟩, ht, rfl⟩ := hband
      rw [hX, mem_preimage, hΨapply k _ ht] at hx
      rcases le_or_gt (1 / 2) |t| with h | h
      · rw [hfix k (s, t) h] at hx
        exact disjoint_left.1 (disjoint_upper_left_outside L H i) hx (hOsub hxO)
      · have hd := hclose k (s, t)
        refine h₂ k s _ t ?_ hx ?_ (hOsub hxO)
        · linarith [abs_sub_abs_le_abs_sub (φ k (s, t)) t]
        · rw [abs_sub_comm]
          linarith [hv.1.2]
    · push Not at hband
      rw [hX, mem_preimage, show Ψ x = x from bandPush_of_notMem φ hband] at hx
      exact disjoint_left.1 (disjoint_upper_left_outside L H i) hx (hOsub hxO)
  -- only the points of the capped circles are pushed onto the translate
  have hv1 : |v.1| + |v.2| < 1 := hv.2.trans (by norm_num)
  have hback : ∀ x, Ψ x ∈ circleSet (translatedLower G v i) →
      x ∈ circleSet (cappedBased L H i).lower := by
    intro x hx
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx
    rw [translatedLower, hG.bands.range_bandCurve] at ha
    obtain ⟨θ, hθ⟩ := ha
    set k := (lowerIndex L H).symm (cappedIndex L H i a) with hk
    have hθs : ((θ, FloerAnalysis.Isotopy.wave v θ) : ℝ × ℝ) ∈ bandStrip :=
      ⟨mem_univ _, abs_lt.1 ((hw θ).trans_lt hv1)⟩
    by_cases hband : ∃ k', ∃ b ∈ bandStrip, G k' b = x
    · obtain ⟨k', ⟨s, t⟩, ht, rfl⟩ := hband
      rw [hΨapply k' _ ht] at hθ
      have hts : ((s, φ k' (s, t)) : ℝ × ℝ) ∈ bandStrip := by
        refine ⟨mem_univ _, ?_⟩
        rcases le_or_gt (1 / 2) |t| with h | h
        · rw [hfix k' (s, t) h]
          exact ht.2
        · exact abs_lt.1 (by linarith [abs_sub_abs_le_abs_sub (φ k' (s, t)) t, hclose k' (s, t),
            hv.2])
      obtain ⟨hkk, h2, n, hn⟩ := hB.eq_of_apply_eq _ _ _ _ hts hθs hθ.symm
      simp only at h2 hn
      have hwave : FloerAnalysis.Isotopy.wave v θ = FloerAnalysis.Isotopy.wave v s := by
        rw [show s = θ + n * (2 * π) by linarith]
        exact ((FloerAnalysis.Isotopy.periodic_wave v).int_mul n θ).symm
      have ht0 : t = 0 := by
        rw [hwave] at h2
        simp only [hφ] at h2
        have h3 : t = FloerAnalysis.Isotopy.wave v s * (1 - max 0 (1 - 2 * |t|)) := by linarith
        have h4 : |1 - max 0 (1 - 2 * |t|)| ≤ 2 * |t| := by
          rw [abs_of_nonneg (sub_nonneg.2 (max_le zero_le_one (by linarith [abs_nonneg t])))]
          linarith [le_max_right (0 : ℝ) (1 - 2 * |t|)]
        have h5 := congrArg (fun y : ℝ => |y|) h3
        simp only [abs_mul] at h5
        have h6 : |t| ≤ (1 / 4) * |t| := by
          rw [h5]
          nlinarith [hw s, hv.2, abs_nonneg (FloerAnalysis.Isotopy.wave v s), abs_nonneg t,
            abs_nonneg (1 - max 0 (1 - 2 * |t|))]
        exact abs_eq_zero.1 (by linarith [abs_nonneg t])
      subst ht0
      subst hkk
      refine mem_iUnion.2 ⟨a, ?_⟩
      have := (hG.core k).subset ⟨s, rfl⟩
      rwa [hk, Equiv.apply_symm_apply] at this
    · push Not at hband
      rw [show Ψ x = x from bandPush_of_notMem φ hband] at hθ
      exact absurd hθ (hband k _ hθs)
  have hq : q ∈ (circleSet (cappedBased L H i).lower ∪ X)ᶜ := by
    rintro (h | h)
    · obtain ⟨a, ha⟩ := mem_iUnion.1 h
      set k := (lowerIndex L H).symm (cappedIndex L H i a) with hk
      have hc : (cappedBased L H i).lower a = lowerCircle L H (lowerIndex L H k) := by
        rw [hk, Equiv.apply_symm_apply]
        rfl
      rw [hc, ← hG.core k] at ha
      obtain ⟨s, rfl⟩ := ha
      refine hpC (Or.inl (mem_iUnion.2 ⟨a, ?_⟩))
      rw [translatedLower, hG.bands.range_bandCurve, ← hqp,
        hΨapply k _ ⟨mem_univ _, by norm_num⟩]
      exact ⟨s, by simp [hφ, hk]⟩
    · exact hpC (Or.inr (hqp ▸ h))
  have hbase := basepoint_mem_connectedComponentIn L H i (ρ := 5 / 32) ⟨by norm_num, by norm_num⟩
    hXO hqO hq
  have hw0 : Ψ (gluedBasepoint L H) = gluedBasepoint L H := bandPush_of_notMem φ fun k a ha he =>
    hG.bands.notMem k a (abs_lt.2 ha.2) (Or.inl he)
  refine ((isPreconnected_connectedComponentIn.image Ψ hΨ.continuousOn
    ).subset_connectedComponentIn ⟨q, mem_connectedComponentIn hq, hqp⟩ ?_)
      ⟨_, hbase, hw0⟩
  rintro _ ⟨x, hx, rfl⟩ (h | h)
  · exact connectedComponentIn_subset _ _ hx (Or.inl (hback x h))
  · exact connectedComponentIn_subset _ _ hx (Or.inr h)

/-- **Outside the right core a translated capped piece has only the region of the basepoint.** -/
theorem exists_translate_baseRegion :
    ∃ τ₀ > 0, ∀ v : ℝ × ℝ, |v.1| + |v.2| < τ₀ → ∀ p ∉ interior (rightCore L H),
      p ∉ circleSet (translatedLower G v i) ∪ circleSet (cappedBased L H i).upper →
      gluedBasepoint L H ∈ connectedComponentIn
        (circleSet (translatedLower G v i) ∪ circleSet (cappedBased L H i).upper)ᶜ p :=
  hG.exists_translate_baseRegion_of_subset i (isOpen_interior (s := rightCore L H)).isClosed_compl
    fun _ hp => mem_left_outside_of_notMem L H hp

variable {v : ℝ × ℝ}

omit hG in
/-- A diagram family of a translate gives one of the capped piece. -/
theorem isDiagramFamily_capped
    (hM : IsDiagramFamily (gluedBased L H) (FloerAnalysis.Isotopy.bandCurve G v)) :
    IsDiagramFamily (cappedBased L H i) (translatedLower G v i) where
  isSmoothEmbedding k := hM.isSmoothEmbedding _
  disjoint _ _ h := hM.disjoint (((lowerIndex L H).symm.injective.comp
    (cappedIndex_injective L H i)).ne h)
  w_notMem _ h := hM.w_notMem (0 : Fin 1) ((iUnion_subset fun k => subset_iUnion
    (fun j => range (FloerAnalysis.Isotopy.bandCurve G v j)) _) h)
  component p hp := by
    set C : Set (GluedSurface L H) := circleSet (FloerAnalysis.Isotopy.bandCurve G v)
    have hsub : circleSet (translatedLower G v i) ⊆ C := iUnion_subset fun k => subset_iUnion
      (fun j => range (FloerAnalysis.Isotopy.bandCurve G v j)) _
    have hC : IsPreconnected Cᶜ := isPreconnected_of_forall (gluedBasepoint L H) fun x hx => by
      obtain ⟨m, hm, -⟩ := hM.component x hx
      exact ⟨connectedComponentIn Cᶜ x, connectedComponentIn_subset _ _, hm,
        mem_connectedComponentIn hx, isPreconnected_connectedComponentIn⟩
    have hdense : Dense Cᶜ := dense_compl_iUnion_range (S := (gluedBased L H).Surface)
      (FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding hM.isSmoothEmbedding hM.disjoint)
    have hpre : IsPreconnected (circleSet (translatedLower G v i))ᶜ :=
      hC.subset_closure (compl_subset_compl.2 hsub) (by rw [hdense.closure_eq]; exact subset_univ _)
    exact ⟨0, hpre.subset_connectedComponentIn hp subset_rfl
      (fun h => hM.w_notMem (0 : Fin 1) (hsub h)), fun b _ => Subsingleton.elim _ _⟩

omit hG in
/-- The translated circles of the capped piece cross its upper circles. -/
theorem crosses_capped
    (hx : CurveFamily.Crosses (FloerAnalysis.Isotopy.bandCurve G v) (gluedBased L H).upper) :
    CurveFamily.Crosses (translatedLower G v i) (cappedBased L H i).upper := fun a b s t h => by
  have hb : (gluedBased L H).upper ((upperIndex L H).symm (Sum.inr b)) =
      (cappedBased L H i).upper b := upper_pieceUpper L H (Sum.inr b)
  have := hx ((lowerIndex L H).symm (cappedIndex L H i a)) ((upperIndex L H).symm (Sum.inr b)) s t
  rw [hb] at this
  exact this h

/-- **A translated capped piece is a split piece** of the translated glued diagram with the band
cores, along every open set about the right one that misses the left one; the marks avoid a given
thin set. -/
theorem exists_isSplitPiece_translate :
    ∃ τ₀ > 0, ∀ v : ℝ × ℝ, |v.1| + |v.2| < τ₀ → ∀ {ε δ : ℝ}
      (V : Set (GluedSurface L H)) (hV : IsOpen V), rightBandCore L H G i ε δ ⊆ V →
      Disjoint V (leftBandCore L H G i ε δ) → ∀ {X : Set (GluedSurface L H)}, Dense Xᶜ →
      ∀ (hM : IsDiagramFamily (gluedBased L H) (FloerAnalysis.Isotopy.bandCurve G v))
        (hx : CurveFamily.Crosses (FloerAnalysis.Isotopy.bandCurve G v) (gluedBased L H).upper),
      ∃ Z : Set (GluedSurface L H), Z.Finite ∧ Disjoint Z X ∧
        IsSplitPiece
          (withCircles (isDiagramFamily_capped i hM) (isDiagramFamily_upper (cappedBased L H i))
            (crosses_capped i hx))
          (withCircles hM (isDiagramFamily_upper (gluedBased L H)) hx)
          (OpenPartialHomeomorph.ofSet V hV) (rightBandCore L H G i ε δ)
          (leftBandCore L H G i ε δ) Z (pieceLower L H i) (pieceUpper L H) := by
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  obtain ⟨τ₀, hτ₀, hbase⟩ := hG.exists_translate_baseRegion i
  refine ⟨min τ₀ 1, by positivity, fun v hv {ε δ} V hV hRV hVL {X} hX hM hx => ?_⟩
  rw [lt_min_iff] at hv
  have hP := isSplitPiece_cappedBased L H i
  have hfam := hG.bands.isCurveFamily_bandCurve hv.2
  set R := rightBandCore L H G i ε δ ∪ leftBandCore L H G i ε δ
  have hnone : CurveFamily.IsCurveFamily
      (fun j : Fin 0 => (j.elim0 : Circle → GluedSurface L H)) :=
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  have hupc : IsClosed (circleSet (upperCircle L H)) := isClosed_iUnion_of_finite fun a =>
    (isCompact_range ((upperCircle_spec L H).1 a).isEmbedding.continuous).isClosed
  obtain ⟨Q, hQf, hQd, hQ⟩ := exists_finite_meets_of_crosses hfam hnone (fun _ j => j.elim0) hupc
    ((hG.isCompact_rightBandCore i ε δ).union (hG.isCompact_leftBandCore i ε δ)).isClosed
    (upper_subset_interior (G := G) i ε δ) hX
  simp only [iUnion_of_empty, union_empty] at hQd hQ
  have hoff : offCurves (range ∘ FloerAnalysis.Isotopy.bandCurve G v)
      (range ∘ (gluedBased L H).upper) =
        (circleSet (FloerAnalysis.Isotopy.bandCurve G v) ∪ circleSet (upperCircle L H))ᶜ := by
    rw [← circleSet_comp (upperCircle L H) (upperIndex L H)]
    rfl
  refine ⟨Q, hQf, disjoint_left.2 fun z hz hzX => disjoint_left.1 hQd hz (Or.inl (Or.inr hzX)),
    { contMDiffOn := contMDiff_id.contMDiffOn
      contMDiffOn_symm := contMDiff_id.contMDiffOn
      isCompact := hG.isCompact_rightBandCore i ε δ
      subset_source := hRV
      isCompact_left := hG.isCompact_leftBandCore i ε δ
      disjoint := hVL
      lower_core := fun k => (image_id _).trans
        (congrArg₂ (· ∩ ·) rfl (image_id _).symm)
      upper_subset := fun k => (hP.upper_subset k).trans (interior_mono subset_union_left)
      upper_eq := fun k => (image_id _).trans (congrArg range (upper_pieceUpper L H (.inr k)).symm)
      upper_left := fun k => (hP.upper_left k).trans (interior_mono subset_union_left)
      neck_subset := fun z hz => ?_
      neck_disjoint := disjoint_left.2 fun z hz h => disjoint_left.1 hQd hz (Or.inl (Or.inl
        (h.imp (fun ⟨_, hb, he⟩ => he ▸ interior_subset hb) fun hb => interior_subset hb)))
      neck_of_notMem := fun p hp h => ?_
      base_of_notMem := fun p hp hK => ?_ }⟩
  · refine hoff.symm ▸ fun hc => disjoint_left.1 hQd hz (Or.inr hc)
  · replace hp : p ∈ (circleSet (FloerAnalysis.Isotopy.bandCurve G v) ∪
        circleSet (upperCircle L H))ᶜ := hoff ▸ (hp : p ∈ offCurves
          (range ∘ FloerAnalysis.Isotopy.bandCurve G v) (range ∘ (gluedBased L H).upper))
    have hpR : p ∉ interior R := by
      intro hi
      have hdisj : Disjoint (rightBandCore L H G i ε δ) (leftBandCore L H G i ε δ) :=
        hVL.mono_left hRV
      rcases interior_subset hi with hr | hl
      · exact h (Or.inl ⟨p, mem_interior.2 ⟨_, fun x hx =>
          (interior_subset hx.1).resolve_right hx.2, isOpen_interior.inter
            (hG.isCompact_leftBandCore i ε δ).isClosed.isOpen_compl, hi,
            disjoint_left.1 hdisj hr⟩, rfl⟩)
      · exact h (Or.inr (mem_interior.2 ⟨_, fun x hx =>
          (interior_subset hx.1).resolve_left hx.2, isOpen_interior.inter
            (hG.isCompact_rightBandCore i ε δ).isClosed.isOpen_compl, hi,
            disjoint_right.1 hdisj hl⟩))
    obtain ⟨z, hz, hzc⟩ := hQ p hp hpR
    refine mem_iUnion₂.2 ⟨z, hz, ?_⟩
    show p ∈ connectedComponentIn (offCurves (range ∘ FloerAnalysis.Isotopy.bandCurve G v)
      (range ∘ (gluedBased L H).upper)) z
    rw [hoff]
    exact connectedComponentIn_eq hzc ▸ mem_connectedComponentIn hp
  · have hp' : p ∉ circleSet (translatedLower G v i) ∪ circleSet (cappedBased L H i).upper := hp
    have h := hbase v hv.1 p (fun hi => hK (interior_mono subset_union_left hi)) hp'
    exact mem_iUnion.2 ⟨0, connectedComponentIn_eq h ▸ mem_connectedComponentIn hp'⟩

end IsNeckBands

end FloerTheory.BorderedUniqueness.Cap

end
