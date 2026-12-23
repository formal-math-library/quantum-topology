/-
The linearised Seiberg-Witten equations and functions of the time on some ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Cuttable
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Joined
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.TermDeriv
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Commutator
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Functions of the time on some ends

Late on the ends of a four-manifold the perturbations of a family of Seiberg-Witten equations only
depend on the slices.  So the linearised equations commute with functions of the time on some of the
ends, up to their gradients.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsAdapted.exists_term_eq`: the perturbations only
  depend on the slices.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsAdapted.commutesWithTime`: the linearised
  equations.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (lateTime_nonpos lateTime_of_ge)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {K κ : Type*}
  {Φ : κ → S.End} {τ s : M → ℝ} {i : K → κ}

/-- **Late on some ends the perturbations only depend on the slices.** -/
theorem IsAdapted.exists_term_eq (hP : P.IsAdapted Φ)
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
    (hs : IsEndTime (fun k => (Φ (i k)).toMetricEnd) s) : ∃ R, ∀ l u v x,
      (∀ y, max R (s y) = max R (s x) → u y = v y) → P.term l u x = P.term l v x := by
  obtain ⟨R₀, hR₀⟩ := hP
  obtain ⟨R, hR, h1⟩ := Family.exists_term_eq h P (max R₀ 0)
  have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
  have h2 {z : M} (hz : τ z ≤ R) : s z ≤ R := by
    by_cases hzm : z ∈ ⋃ k, (Φ (i k)).toMetricEnd.map.target
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hzm
      obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (Φ (i k)).map.source, (Φ (i k)).map p = z :=
        ⟨_, (Φ (i k)).map.map_target hk, (Φ (i k)).map.right_inv hk⟩
      refine (hs.apply_map k p hp).trans_le ?_
      have h3 : (Φ (i k)).sign * p.1 ≤ R := (h.apply_map (i k) p hp).symm.trans_le hz
      rcases le_total ((Φ (i k)).sign * p.1 - 1) 2 with h4 | h4
      · exact (lateTime_nonpos h4).trans hR0
      · exact (lateTime_of_ge h4).trans_le (by linarith)
    · exact (hs.eq_neg_one z hzm).trans_le (le_trans (by norm_num) hR0)
  refine ⟨R, fun l u v x huv => ?_⟩
  rcases le_or_gt (τ x) (max R₀ 0) with hx | hx
  · exact h1 l u v x hx fun z hz => huv z (by
      rw [max_eq_left (h2 hz), max_eq_left (h2 (hx.trans hR))])
  · obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := h.exists_map_eq ((le_max_right _ _).trans_lt hx)
    have h3 (y' : (Φ k).datum.Slice) : (t, y') ∈ (Φ k).map.source :=
      ((Φ k).toMetricEnd.mem_source_map (t, y')).2 (((Φ k).toMetricEnd.mem_source_map (t, y)).1 hp)
    have h4 (y' : (Φ k).datum.Slice) : s ((Φ k).map (t, y')) = s ((Φ k).map (t, y)) := by
      by_cases hk : ∃ k', i k' = k
      · obtain ⟨k', rfl⟩ := hk
        exact (hs.apply_map k' (t, y') (h3 y')).trans (hs.apply_map k' (t, y) (h3 y)).symm
      · have h5 (y' : (Φ k).datum.Slice) : s ((Φ k).map (t, y')) = -1 := by
          refine hs.eq_neg_one _ fun h6 => ?_
          obtain ⟨k', hk'⟩ := mem_iUnion.1 h6
          exact disjoint_left.1 (h.disjoint fun h7 => hk ⟨k', h7⟩) hk'
            ((Φ k).map.map_source (h3 y'))
        exact (h5 y').trans (h5 y).symm
    have h5 : R₀ < (Φ k).sign * t :=
      (le_max_left _ _).trans_lt (hx.trans_eq (h.apply_map k (t, y) hp))
    refine (hR₀ k l u t y h5).trans (Eq.trans ?_ (hR₀ k l v t y h5).symm)
    refine (Φ k).term_congr fun _ _ y' => ?_
    rw [(Φ k).map.left_inv (h3 y)]
    exact huv _ (congrArg (max R) (h4 y'))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {Ψ : Type*} [NormedAddCommGroup Ψ]
  [NormedSpace ℝ Ψ] {C : Λ → (M → PairSpace) → Ψ} {z : Λ × (M → PairSpace)}
  {D : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Ψ}

/-- **The linearised equations commute with functions of the time** on some of the ends, up to their
gradients. -/
theorem IsAdapted.commutesWithTime (hP : P.IsAdapted Φ)
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
    (hs : IsEndTime (fun k => (Φ (i k)).toMetricEnd) s) (hz : S.pairs.IsSmooth z.2)
    (hD : (P.problem C).IsLinearization z D) : CommutesWithTime s D 1 := by
  have hsc : Continuous s := hs.contMDiff.continuous
  obtain ⟨R, hR⟩ := hP.exists_term_eq h hs
  obtain ⟨R', hR'⟩ := P.isCompact_core.bddAbove_image hsc.continuousOn
  obtain ⟨a, ha, ha'⟩ : ∃ a, R ≤ a ∧ R' < a := ⟨max R (R' + 1), le_max_left _ _,
    (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right R (R' + 1))⟩
  refine ⟨a, fun δ p hp hp0 J => ?_⟩
  refine MetricBundle.jets_induction
    (P := fun J => ‖(D (0, hp.cutJets S.pairs.isIdentification_refl J)).1 -
      hp.cutLp _ (D (0, J)).1‖ ≤ 1 * δ * ‖J‖)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun J w _ hJ => ?_) J
  have hJ' := hp.isJet_cutJets S.pairs.isIdentification_refl hJ
  generalize hp.cutJets S.pairs.isIdentification_refl J = J' at hJ' ⊢
  rw [one_mul]
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := δ) (g := S.pairs.jetValue J) ?_).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ J.1) hp.nonneg)
  filter_upwards [Lp.coeFn_sub (D (0, J')).1 (hp.cutLp _ (D (0, J)).1),
    hp.coeFn_cutLp (D (0, J)).1, hJ.fst_ae_eq, (hD 0 J w hJ).1, (hD 0 J' _ hJ').1]
    with x h1 h2 h3 h4 h5
  have hp1 {t : ℝ} : p t = p (max a t) := by
    rcases le_total t a with h0 | h0
    · rw [max_eq_left h0, hp0 t h0]
    · rw [max_eq_right h0]
  have h6 := hasDerivAt_sliceEquation_smul (P := P.problem C) (q := (D (0, J)).1 x) hz hJ.isSmooth
    hp.contMDiff (fun hx => ?_) (fun u v huv => hR z.1 u v x fun y hy => huv y ?_) h4
  · have h7 : (D (0, J')).1 x - p (s x) • (D (0, J)).1 x =
        ∑ k, frameDeriv T.frame k (p ∘ s) x • pairSymbol k (w x) :=
      sub_eq_of_eq_add' (h5.unique h6)
    have h8 : S.pairs.jetValue J x = w x := h3
    rw [h1, Pi.sub_apply, h2, h8]
    refine (congrArg norm h7).trans_le ?_
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hp.nonneg (norm_nonneg _))).2
    rw [isDiracSymbol_pairSymbol.norm_sum_smul_sq, mul_pow]
    exact mul_le_mul_of_nonneg_right (hp.sum_sq_frameDeriv_le x) (sq_nonneg _)
  · have h7 : s x < a :=
      (hR' (mem_image_of_mem s (not_imp_comm.1 (P.metric_eq_one z.1) hx))).trans_lt ha'
    filter_upwards [(isOpen_lt hsc continuous_const).mem_nhds h7] with y hy
    exact (hp0 _ (le_of_lt hy)).trans (hp0 _ h7.le).symm
  · have h7 (t : ℝ) : max a t = max a (max R t) := by rw [← max_assoc, max_eq_left ha]
    exact hp1.trans ((congrArg p ((h7 _).trans ((congrArg (max a) hy).trans (h7 _).symm))).trans
      hp1.symm)

end FurtherProofs.MonopoleKnot.SpincBundle.Family
