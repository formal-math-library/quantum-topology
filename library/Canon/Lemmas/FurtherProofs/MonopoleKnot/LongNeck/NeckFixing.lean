/-
Gauge fixing near glued pairs on four-manifolds with longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Constants
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedOrders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Decaying
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.GluedGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.OtherMetric
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.NearTransforms

/-!
# Gauge fixing on long necks

Let two pairs on the halves of longer and longer necks have the same irreducible limits on the neck.
Each pair which is near the glued pair in `L²_2` has a gauge transform in the slice through the
glued pair.  The constants do not depend on the length of the neck, nor on the metric if it is near
a given one.

## Main result

* `FurtherProofs.MonopoleKnot.IsStretching.exists_fixing_eq_zero`
-/

open scoped Manifold ContDiff NNReal Topology
open Set Manifold Filter Module MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open PropertyP (neckLeft twoPartsConst)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L] [T2Space L]
  [SigmaCompactSpace L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R] [T2Space R]
  [SigmaCompactSpace R]
  {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*} [Finite K] [Finite κ]
  [Finite κ'] {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ}
  {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ} {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {W : ∀ i, (S i).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {P : ∀ i, (S i).Family (Λ × Λ')}
  {P' : S'.Family Λ} {P'' : S''.Family Λ'} {C : ∀ i, Λ × Λ' → (M i → PairSpace) → Φ × Φ'}
  {C' : Λ → (L → PairSpace) → Φ} {C'' : Λ' → (R → PairSpace) → Φ'}
  {a : L → PairSpace} {b : R → PairSpace} {x : ∀ k, MonopoleFloer.Field (N k).Slice}
  {y : ∀ k, MonopoleFloer.Field (N₁ k).Slice} {y' : ∀ k, MonopoleFloer.Field (N₂ k).Slice}

omit [Finite K] in
/-- The constants of a half. -/
private theorem exists_isMetricBound_and {κ : Type*} [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ}
    (W : S'.Ends N ε) {i : K → κ} (hs : IsEndTime (fun k => (W.toEnd (i k)).toMetricEnd) s)
    (hs' : T'.IsNeckTime s) {x : ∀ k, MonopoleFloer.Field (N k).Slice}
    (hx : ∀ k, IsSmoothField (x k)) (ha : SpincBundle.IsAsymptotic W.toEnd a x) (P : S'.Family Λ)
    (m₀ : Λ) : ∃ B : ℝ≥0, (∀ᶠ m in 𝓝 m₀, S'.IsMetricBound (P.metric m) B) ∧
      PropertyP.IsSobolevPiece I' T'.frame univ B ∧ ∀ r : ℝ, 1 ≤ r → ∀ x, S'.pairs.orderSize 2
        (fun x => neckLeft (s x / r - 1) • neckLeft (s x / r - 1) • a x) x ≤ B := by
  obtain ⟨N', h1, h2⟩ := W.isEndSystem.exists_isCurvatureBound_forms
  obtain ⟨B, hB⟩ := S'.exists_isMetricBound h1 h2 P.isSmoothFamily_metric P.isCompact_core
    (fun l x hx => P.metric_eq_one l hx) m₀
  obtain ⟨Q, hQ⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨c, hc⟩ := hs.exists_hasHessianBound W.isEndSystem
  obtain ⟨A, hA⟩ := SpincBundle.exists_orderSize_le_of_isAsymptotic W.isEndSystem ha.1 hx ha.2 2
  obtain ⟨D, hD⟩ := hs'.exists_orderSize_cut_le hc ha.1 hA
  exact ⟨max B (max Q D), hB.mono fun _ h => h.mono (le_max_left _ _),
    hQ.mono subset_rfl ((le_max_left _ _).trans (le_max_right _ _)), fun r hr x =>
      (hD r hr x).trans (ENNReal.coe_le_coe.2 ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-- **The constants of glued pairs** do not depend on the length of the neck. -/
private theorem IsStretching.exists_constants (h : IsStretching l X W' W'' W P P' P'' C C' C'')
    (hx : ∀ k, (N k).IsNondegenerate (x k)) (hy : ∀ k, (N₁ k).IsNondegenerate (y k))
    (hy' : ∀ k, (N₂ k).IsNondegenerate (y' k))
    (ha : SpincBundle.IsAsymptotic W'.toEnd a fun | .inl k => x k | .inr k => y k)
    (hb : SpincBundle.IsAsymptotic W''.toEnd b fun | .inl k => x k | .inr k => y' k)
    (m₀ : Λ × Λ') : ∃ (B : ℝ≥0) (δ : ℝ), 0 < B ∧ 0 < δ ∧ ∀ᶠ i in l,
      HasPhaseGap (T i) (fun q => ((X i).glue a b q).snd) B ∧
        PropertyP.IsSobolevPiece I (T i).frame univ B ∧
          (∀ q, (S i).plus.orderSize 2 (fun q => ((X i).glue a b q).snd) q ≤ B) ∧
            ∀ m, ‖m - m₀‖ ≤ δ → (S i).IsMetricBound ((P i).metric m) B := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨1, 1, one_pos, one_pos, .of_forall fun i => hι.elim i⟩
  obtain ⟨B', hB', hQ', hD'⟩ := exists_isMetricBound_and W' (i := .inl)
    (h.isNeckOf i₀).isEndTime_left (X i₀).isNeckTime_left
    (by rintro (k | k); exacts [(hx k).1.smooth, (hy k).1.smooth]) ha P' m₀.1
  obtain ⟨B'', hB'', hQ'', hD''⟩ := exists_isMetricBound_and W'' (i := .inl)
    (h.isNeckOf i₀).isEndTime_right (X i₀).isNeckTime_right
    (by rintro (k | k); exacts [(hx k).1.smooth, (hy' k).1.smooth]) hb P'' m₀.2
  obtain ⟨G, hG⟩ := h.exists_hasPhaseGap_glue hx hy hy' ha hb
  obtain ⟨B, b0, b1, b2, b3, b4, b5⟩ : ∃ B : ℝ≥0, 1 ≤ B ∧ B' ≤ B ∧ B'' ≤ B ∧ B' + B'' ≤ B ∧
      G ≤ B ∧ twoPartsConst 4 1 (max B' B'') ≤ B :=
    ⟨max (max 1 (max B' B'')) (max (B' + B'') (max G (twoPartsConst 4 1 (max B' B'')))), by simp⟩
  obtain ⟨δ, hδ, h1⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((hB'.prod_inl_nhds m₀.2).and (hB''.prod_inr_nhds m₀.1))
  obtain ⟨R₀, hR₀⟩ := h.exists_isHalf
  refine ⟨B, δ, one_pos.trans_le b0, hδ, ?_⟩
  filter_upwards [hG, h.tendsto.eventually_gt_atTop 1] with i hGi hi
  have hp := (h.isNeckOf i).isIdentification_plus_left
  have hp' := (h.isNeckOf i).isIdentification_plus_right
  refine ⟨hGi.mono b4, ((X i).isSobolevPiece hi (hQ'.mono subset_rfl (le_max_left _ _))
    (hQ''.mono subset_rfl (le_max_right _ _))).mono subset_rfl b5, fun q => ?_, fun m hm => ?_⟩
  · exact (MetricBundle.orderSize_snd_le 2 q ((X i).isSmooth_glue
      (SpincBundle.isIdentification_pairs hp) (SpincBundle.isIdentification_pairs hp') ha.1
        hb.1)).trans (((X i).orderSize_glue_le (SpincBundle.isIdentification_pairs hp)
          (SpincBundle.isIdentification_pairs hp') ha.1 hb.1 (hD' _ hi.le) (hD'' _ hi.le) q).trans
            (ENNReal.coe_le_coe.2 b3))
  · obtain ⟨h2, h3⟩ := h1 (mem_closedBall_iff_norm.2 hm)
    exact SpincBundle.isMetricBound_of_halves (X i) hp hp' ((hR₀ i).1.metric_eq m)
      ((hR₀ i).2.1.metric_eq m) (h2.mono b1) (h3.mono b2)

variable [∀ i, T2Space (M i)]

/-- **Gauge fixing on long necks.** -/
theorem IsStretching.exists_fixing_eq_zero (hE : finrank ℝ E = 4)
    (h : IsStretching l X W' W'' W P P' P'' C C' C'') (hx : ∀ k, (N k).IsNondegenerate (x k))
    (hy : ∀ k, (N₁ k).IsNondegenerate (y k)) (hy' : ∀ k, (N₂ k).IsNondegenerate (y' k))
    (ha : SpincBundle.IsAsymptotic W'.toEnd a fun | .inl k => x k | .inr k => y k)
    (hb : SpincBundle.IsAsymptotic W''.toEnd b fun | .inl k => x k | .inr k => y' k)
    (m₀ : Λ × Λ') : ∃ B δ : ℝ, 0 < δ ∧ ∀ᶠ i in l, ∀ m, ‖m - m₀‖ ≤ δ →
      ∀ v (J : (S i).pairs.secondJets), (S i).pairs.IsSecondJet J.1 v → ‖J‖ ≤ δ →
        ∃ g w, ∃ J' : (S i).pairs.secondJets, IsGaugeBetween (T i) ((X i).glue a b) v w g ∧
          (S i).theory.fixing ((P i).metric m) ((X i).glue a b) w = 0 ∧
            (S i).pairs.IsSecondJet J'.1 w ∧ ‖J'‖ ≤ B * ‖J‖ := by
  obtain ⟨B, δ, hB, hδ, h1⟩ := h.exists_constants hx hy hy' ha hb m₀
  refine ⟨2 ^ 63 * B ^ 58, min δ (2 ^ 51 * B ^ 65)⁻¹, lt_min hδ (by positivity), ?_⟩
  filter_upwards [h1] with i ⟨h2, h3, h4, h5⟩ m hm v J hJ hJδ
  have hτ := (W i).isEndSystem.isSecondExhaustion
  have hu := (X i).isSmooth_glue
    (SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_left)
    (SpincBundle.isIdentification_pairs (h.isNeckOf i).isIdentification_plus_right) ha.1 hb.1
  obtain ⟨g, w, hg, hw, -, J', hJ', hJJ'⟩ :=
    (h5 m (hm.trans (min_le_left _ _))).exists_isGaugeBetween hE hτ
      (hτ.stretch (P i).isCompact_core fun x hx => (P i).metric_eq_one m hx) hu h4 h2 h3 hJ
        (hJδ.trans (min_le_right _ _))
  exact ⟨g, w, J', hg, hw, hJ', hJJ'⟩

end FurtherProofs.MonopoleKnot
