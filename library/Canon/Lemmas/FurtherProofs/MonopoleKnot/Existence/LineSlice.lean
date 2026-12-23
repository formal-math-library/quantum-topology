/-
Gauge fixing near a path of pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.CylinderSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.EquationMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Gap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.SecondSlice

/-!
# Gauge fixing near a path of pairs

A section `v` of class `L²_2` is added to a path which is constant far out, between pairs whose
spinors are not zero.  Every pair near the sum is gauge equivalent to one in the slice of the sum,
and the norm of the difference grows at most by a factor.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isBoundedSection_pathEquiv`: the path is bounded with
  two derivatives.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_slice`: the gauge fixing.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

private theorem HasPhaseGap.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {φ : M → ℍ[ℝ]}
    {C C' : ℝ≥0} (h : HasPhaseGap T φ C) (hC : C ≤ C') : HasPhaseGap T φ C' where
  aestronglyMeasurable := h.aestronglyMeasurable
  nonneg := h.nonneg
  le x := (h.le x).trans hC
  norm_le := IsGapped.norm_le h
  eLpNorm_le J := (h.eLpNorm_le J).trans (by gcongr)
  sq_norm_le J := (h.sq_norm_le J).trans (mul_le_mul_of_nonneg_right hC (by
    have := h.nonneg
    positivity))

namespace SliceDatum

variable {D : SliceDatum} {C : Set (MonopoleFloer.Field D.Slice)}
  {b : ℝ → MonopoleFloer.Field D.Slice} {v w : ℝ × D.Slice → PairSpace}
  {J : D.spinc.pairs.secondJets}

variable (D) in
theorem isIdentification_translate (c : ℝ) :
    D.spinc.pairs.IsIdentification D.spinc.pairs (translate D.Slice c) :=
  SpincBundle.isIdentification_pairs ((sliceSpinors D.isLocalFrameOn D.contMDiff_field
    D.field_ne_zero).toMetricBundle.isIdentification_translate c)

theorem IsBoundedSection.add (hv : D.IsBoundedSection v) (hw : D.IsBoundedSection w) :
    D.IsBoundedSection (v + w) := by
  refine ⟨hv.isBounded.add hw.isBounded, ?_⟩
  have h : D.spinc.pairs.gradient (v + w) =
      fun x => D.spinc.pairs.gradient v x + D.spinc.pairs.gradient w x := funext fun x =>
    MetricBundle.gradient_add (hv.isBounded.isSmooth.isDiffAt x) (hw.isBounded.isSmooth.isDiffAt x)
  rw [h]
  exact hv.isBounded_gradient.add hw.isBounded_gradient

/-- The base path is constant far out. -/
theorem pathEquiv_eq_of_isBasePath (hb : IsBasePath C b) {s t : ℝ}
    (h : 1 ≤ s ∧ 1 ≤ t ∨ s ≤ -1 ∧ t ≤ -1) (y : D.Slice) :
    D.pathEquiv (0, b) (s, y) = D.pathEquiv (0, b) (t, y) := by
  have h1 : b s = b t := by
    rcases h with h | h
    · obtain ⟨x, -, hx⟩ := hb.exists_eq_right
      rw [hx s h.1, hx t h.2]
    · obtain ⟨x, -, hx⟩ := hb.exists_eq_left
      rw [hx s h.1, hx t h.2]
  exact congrArg (fun x => D.pathEquiv (0, fun _ => x) (0, y)) h1

theorem isBoundedSection_pathEquiv (hb : IsBasePath C b) :
    D.IsBoundedSection (D.pathEquiv (0, b)) := by
  have h := MetricBundle.isBounded_of_forall_eq D.isIdentification_translate
    ((isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).2
      (contMDiff_const.prodMk_space (hb.smooth.1.prodMk_space hb.smooth.2)))
    fun s t y h => pathEquiv_eq_of_isBasePath hb h y
  exact ⟨h.1, h.2⟩

/-- **The spinor of a pair near a base path** has a gap. -/
private theorem exists_hasPhaseGap (hC : ∀ x ∈ C, x.2 ≠ 0) (hb : IsBasePath C b)
    (hv : D.IsBoundedSection v) (hv4 : MemLp v 4 D.metric.cylinder.volume) : ∃ K : ℝ≥0,
      HasPhaseGap D.metric.cylinder (fun x => ((D.pathEquiv (0, b) + v) x).snd) K := by
  obtain ⟨τ, hτ⟩ := D.metric.exists_isEndSystem_cylinder
  obtain ⟨K, hK⟩ := D.metric.exists_isSobolevPiece_cylinder
  have hw := isBoundedSection_pathEquiv hb
  obtain ⟨B, hB⟩ := (hw.add hv).isBounded.exists_bound
  have hu := (MetricBundle.isSmooth_prod.1 (hw.add hv).isBounded.isSmooth).2
  have ht (t : ℝ) (U : Set (ℝ × D.Slice)) (hU : IsClopen U) (hU' : U.Nonempty) :
      ∃ x ∈ U, t < τ x := by
    rw [(isClopen_iff.1 hU).resolve_left hU'.ne_empty]
    by_contra! h
    exact (hτ.isCompact_le t).ne_univ (eq_univ_of_forall fun x => h x (mem_univ x))
  have hℓ (k : Bool) : Continuous fun y : D.Slice =>
      ‖(D.pathEquiv (0, b) (bif k then 1 else -1, y)).snd‖ :=
    (MetricBundle.isSmooth_prod.1 hw.isBounded.isSmooth).2.continuous_norm.comp
      (Continuous.prodMk_right _)
  have hℓ' (k : Bool) (U : Set D.Slice) (hU : IsClopen U) (hU' : U.Nonempty) :
      ∃ y ∈ U, ‖(D.pathEquiv (0, b) (bif k then 1 else -1, y)).snd‖ ≠ 0 := by
    rw [(isClopen_iff.1 hU).resolve_left hU'.ne_empty]
    have h1 : (b (bif k then 1 else -1)).2 ≠ 0 := by
      obtain ⟨x, hx, hbx⟩ := hb.exists_eq_left
      obtain ⟨x', hx', hbx'⟩ := hb.exists_eq_right
      cases k
      · exact (hbx _ le_rfl).symm ▸ hC x hx
      · exact (hbx' _ le_rfl).symm ▸ hC x' hx'
    obtain ⟨y, hy⟩ := Function.ne_iff.1 h1
    exact ⟨y, mem_univ y, (norm_toSpinor D.isLocalFrameOn D.contMDiff_field
      D.field_ne_zero).trans_ne (norm_ne_zero_iff.2 hy)⟩
  obtain ⟨δ, hδ, h1⟩ := hτ.exists_hasPhaseGap (C := K + 1 + ⟨B ^ 2, sq_nonneg B⟩) ht
    (fun J => ((MetricBundle.trivial D.metric.cylinder ℝ).isEmbedded hK J).trans
      (mul_le_mul' (mod_cast le_self_add) le_rfl)) hℓ hℓ'
  obtain ⟨R, hR⟩ := hv.isBounded.exists_norm_le_of_memLp D.isIdentification_translate
    D.spinc.isParallelSymbol_pairSymbol isDiracSymbol_pairSymbol hv4 hδ
  obtain ⟨K', hK'⟩ := h1 (max R 0)
  refine ⟨K', hK' _ hu.stronglyMeasurable (fun x => ?_) fun k s hs y => ?_⟩
  · exact (pow_le_pow_left₀ (norm_nonneg _) ((WithLp.norm_snd_le _ _).trans (hB x).1) 2).trans
      (NNReal.coe_le_coe.2 (le_add_self : (⟨B ^ 2, sq_nonneg B⟩ : ℝ≥0) ≤ _))
  · have h2 : (1 ≤ s + (bif k then 1 else -1) ∧ (1 : ℝ) ≤ (bif k then 1 else -1) ∨
        s + (bif k then 1 else -1) ≤ -1 ∧ (bif k then 1 else -1) ≤ (-1 : ℝ)) ∧
          R ≤ |s + (bif k then 1 else -1)| := by
      have h3 := (le_max_left R 0).trans_lt hs
      have h4 := (le_max_right R 0).trans_lt hs
      cases k
      · change R < -1 * s at h3
        change 0 < -1 * s at h4
        exact ⟨.inr ⟨by simp; linarith, le_rfl⟩, le_trans (by simp; linarith) (neg_le_abs _)⟩
      · change R < 1 * s at h3
        change 0 < 1 * s at h4
        exact ⟨.inl ⟨by simp; linarith, le_rfl⟩, le_trans (by simp; linarith) (le_abs_self _)⟩
    have h3 := pathEquiv_eq_of_isBasePath hb h2.1 y
    have h4 := abs_norm_sub_norm_le ((D.pathEquiv (0, b) + v) (s + (bif k then 1 else -1), y)).snd
      (D.pathEquiv (0, b) (bif k then 1 else -1, y)).snd
    refine h4.trans (le_trans (le_of_eq (congrArg norm ?_)) ((WithLp.norm_snd_le _ _).trans
      (hR _ h2.2 y)))
    rw [← h3]
    exact add_sub_cancel_left _ _

/-- The bounds of the derivatives of the spinor. -/
private theorem IsBoundedSection.exists_bound (hv : D.IsBoundedSection v) : ∃ K : ℝ,
    (∀ x, ‖D.spinc.plus.gradient (fun y => (v y).snd) x‖ ≤ K) ∧
      ∀ x, ‖D.spinc.plus.forms.gradient (D.spinc.plus.gradient fun y => (v y).snd) x‖ ≤ K := by
  have hL : IsParallel D.spinc.pairs D.spinc.plus (WithLp.sndL 2 ℝ _ _).toLinearMap :=
    isParallel_sndL
  obtain ⟨K, hK⟩ := (hv.isBounded.map hL).exists_bound
  obtain ⟨K', hK'⟩ := (hv.isBounded_gradient.map hL.forms).exists_bound
  rw [← MetricBundle.gradient_map hL hv.isBounded.isSmooth] at hK'
  exact ⟨max K K', fun x => (hK x).2.trans (le_max_left _ _),
    fun x => (hK' x).2.trans (le_max_right _ _)⟩

variable (D) in
/-- The bounds of the geometry of the cylinder. -/
private theorem exists_geometry : ∃ K : ℝ≥0,
    (MetricBundle.trivial D.metric.cylinder ℝ).forms.IsCurvatureBound K ∧
      (MetricBundle.trivial D.metric.cylinder ℝ).forms.forms.IsCurvatureBound K ∧
      PropertyP.IsSobolevPiece (𝓘(ℝ, ℝ).prod (𝓡 3)) D.metric.cylinder.frame univ K := by
  obtain ⟨K₁, h1⟩ := D.metric.exists_isSobolevPiece_cylinder
  have h2 (c : ℝ) := (MetricBundle.isIdentification_trivial ℝ
    (D.metric.isIdentification_translate c)).forms
  obtain ⟨K₂, h3⟩ := MetricBundle.exists_isCurvatureBound_of_translate h2
  obtain ⟨K₃, h4⟩ := MetricBundle.exists_isCurvatureBound_of_translate fun c => (h2 c).forms
  have hK (c : ℝ) : ∀ᶠ K : ℝ≥0 in atTop, c ≤ K :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).eventually_ge_atTop c
  obtain ⟨K, k1, k2, k3⟩ := ((hK K₁).and ((hK K₂).and (hK K₃))).exists
  exact ⟨K, h3.mono k2, h4.mono k3, h1.mono subset_rfl k1⟩

/-- The bounds of a pair near a base path. -/
private theorem exists_bounds (hC : ∀ x ∈ C, x.2 ≠ 0) (hb : IsBasePath C b)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hv : D.IsBoundedSection v) : ∃ K : ℝ≥0,
      (MetricBundle.trivial D.metric.cylinder ℝ).forms.IsCurvatureBound K ∧
      (MetricBundle.trivial D.metric.cylinder ℝ).forms.forms.IsCurvatureBound K ∧
      (∀ x, ‖D.spinc.plus.gradient (fun y => ((D.pathEquiv (0, b) + v) y).snd) x‖ ≤ K) ∧
      (∀ x, ‖D.spinc.plus.forms.gradient (D.spinc.plus.gradient
        fun y => ((D.pathEquiv (0, b) + v) y).snd) x‖ ≤ K) ∧
      HasPhaseGap D.metric.cylinder (fun x => ((D.pathEquiv (0, b) + v) x).snd) K ∧
      PropertyP.IsSobolevPiece (𝓘(ℝ, ℝ).prod (𝓡 3)) D.metric.cylinder.frame univ K := by
  choose K₁ h1 h2 h3 using D.exists_geometry
  choose K₂ h4 h5 using ((isBoundedSection_pathEquiv hb).add hv).exists_bound
  have hJ4 := (D.spinc.pairs.isEmbedded h3).eLpNorm_le (J := D.spinc.pairs.toJet J) hJ.fst
  choose K₃ h6 using exists_hasPhaseGap hC hb hv
    ⟨hv.isBounded.isSmooth.stronglyMeasurable.aestronglyMeasurable,
      hJ4.trans_lt ENNReal.coe_lt_top⟩
  have hK (c : ℝ) : ∀ᶠ K : ℝ≥0 in atTop, c ≤ K :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).eventually_ge_atTop c
  choose K k1 k2 k3 using ((hK K₁).and ((hK K₂).and (hK K₃))).exists
  exact ⟨K, h1.mono k1, h2.mono k1, fun x => (h4 x).trans k2, fun x => (h5 x).trans k2, h6.mono k3,
    h3.mono subset_rfl k1⟩

/-- **Slices**: near a pair which is close to a base path, every pair is gauge equivalent to one in
the slice. -/
theorem exists_slice (hC : ∀ x ∈ C, x.2 ≠ 0) (hb : IsBasePath C b)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hv : D.IsBoundedSection v) : ∃ K δ : ℝ, 0 < δ ∧
      ∀ (J' : D.spinc.pairs.secondJets) v', D.spinc.pairs.IsSecondJet J'.1 v' → ‖J'‖ ≤ δ →
        ∃ (J'' : D.spinc.pairs.secondJets) (w : _), D.spinc.pairs.IsSecondJet J''.1 w ∧
          ‖J''‖ ≤ K * ‖J'‖ ∧
          SpincBundle.fixing D.metric.cylinder (D.pathEquiv (0, b) + v) w = 0 ∧
          IsGaugeEquivalent D.metric.cylinder (D.pathEquiv (0, b) + v + v')
            (D.pathEquiv (0, b) + v + w) := by
  choose τ hτ using D.metric.exists_isEndSystem_cylinder
  choose K h1 h2 h3 h4 h5 h6 using exists_bounds hC hb hJ hv
  refine ⟨2 ^ 19 * (1 + K) ^ 6, (32 * (1 + K) ^ 7)⁻¹, by positivity, fun J' v' hJ' hδ => ?_⟩
  have hδ' : 32 * (1 + K) ^ 7 * ‖J'‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hδ (by positivity)).trans (mul_inv_cancel₀ (by positivity)).le
  choose g w hg hw _ J'' hJ'' hle using exists_isGaugeBetween_second (by simp)
    hτ.isSecondExhaustion h1 h2 ((isBoundedSection_pathEquiv hb).add hv).isBounded.isSmooth h3 h4 h5
    h6 hJ' hδ'
  exact ⟨J'', w, hJ'', hle, hw, g, hg.contMDiff, hg.norm_eq_one, hg.gauge_eq⟩

end SliceDatum

end FurtherProofs.MonopoleKnot
