/-
Gauge transformations near one act nearly as the identity.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Product
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.PairAction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.CircleProduct
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.DistanceGauge

/-!
# Gauge transformations near one

A gauge transformation which is near one, and whose form is small in `L⁴`, acts nearly as the
identity on the pairs of class `L²_1`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.norm_le_of_isParallelPairing`: products with small
  sections.
* `FurtherProofs.MonopoleKnot.norm_turnJets_sub_le`: gauge transformations near one.
* `FurtherProofs.MonopoleKnot.exists_norm_turnJets_mul_sub_le`: those near a given one.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]

/-- **Products with small sections.** -/
theorem InstantonKnot.MetricBundle.norm_le_of_isParallelPairing {n : ℕ} {T : MetricFrame I M n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
    {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}
    {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
    (h : ∀ p q, ‖B p q‖ ≤ ‖p‖ * ‖q‖) {C δ : ℝ≥0} (hC : F'.IsEmbedded C) {a : M → V}
    (ha : F.IsSmooth a) (h0 : ∀ x, ‖a x‖ ≤ δ) (h4 : eLpNorm (F.gradient a) 4 T.volume ≤ δ)
    {J : F'.jets} {w : M → V'} (hJ : F'.IsJet J.1 w) {K : F''.jets}
    (hK : F''.IsJet K.1 fun x => B (a x) (w x)) : ‖K‖ ≤ (2 + C) * δ * ‖J‖ := by
  have h1 : ‖K.1.fst‖ ≤ δ * ‖J.1.fst‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hK.fst_ae_eq, hJ.fst_ae_eq] with x hx hx'
    rw [hx, hx']
    exact (h _ _).trans (mul_le_mul_of_nonneg_right (h0 x) (norm_nonneg _))
  have h2 : ‖K.1.snd‖ ≤ δ * ‖J.1.snd‖ + δ * (C * ‖J‖) := by
    have h442 : ENNReal.HolderTriple 4 4 2 := SeibergWitten.holderTriple_four
    have h3 : eLpNorm K.1.snd 2 T.volume ≤ δ * eLpNorm J.1.snd 2 T.volume + δ * (C * ‖J‖₊) := by
      refine (eLpNorm_mono_ae_real (g := (fun x => δ * ‖J.1.snd x‖) +
        fun x => ‖F.gradient a x‖ * ‖F'.jetValue J x‖) ?_).trans ((eLpNorm_add_le ?_ ?_
          one_le_two).trans (add_le_add ?_ ?_))
      · filter_upwards [hK.snd_ae_eq, hJ.fst_ae_eq, hJ.snd_ae_eq] with x hx h5 h6
        have h7 : F'.jetValue J x = w x := h5
        rw [hx, hB.gradient (ha.isDiffAt x) (hJ.isSmooth.isDiffAt x), Pi.add_apply, h6, h7,
          mul_comm ‖F.gradient a x‖]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact norm_mapForm_le_mul δ.2 (fun p => (h _ p).trans
            (mul_le_mul_of_nonneg_right (h0 x) (norm_nonneg p))) _
        · exact norm_mapForm_le_mul (norm_nonneg _) (fun p => (h p _).trans_eq (mul_comm _ _)) _
      · exact (Lp.aestronglyMeasurable _).norm.const_mul _
      · exact (ha.stronglyMeasurable_gradient.norm.aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable (F'.jetValue J)).norm
      · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := δ) (ae_of_all _ fun x => by simp) 2
      · refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4)
          (Lp.aestronglyMeasurable (F'.jetValue J)).norm
            ha.stronglyMeasurable_gradient.norm.aestronglyMeasurable).trans ?_
        rw [eLpNorm_norm, eLpNorm_norm]
        exact mul_le_mul' h4 (hC J)
    rw [← Lp.enorm_def, ← Lp.enorm_def, enorm_eq_nnnorm, enorm_eq_nnnorm] at h3
    exact_mod_cast h3
  have h3 : ‖J.1.fst‖ ≤ ‖J‖ := WithLp.norm_fst_le _ J.1
  have h5 : ‖J.1.snd‖ ≤ ‖J‖ := WithLp.norm_snd_le _ J.1
  refine (norm_le_norm_fst_add_norm_snd K.1).trans ((add_le_add h1 h2).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left h3 δ.coe_nonneg,
    mul_le_mul_of_nonneg_left h5 δ.coe_nonneg]

namespace MonopoleKnot

open InstantonKnot

private theorem turnPair_sub (z : ℂ) (p : PairSpace) : turnPair z p - p = phasePair (z - 1) p := by
  rw [sub_eq_iff_eq_add', add_phasePair, turnPair_apply]

private theorem norm_phasePair_le (z : ℂ) (p : PairSpace) : ‖phasePair z p‖ ≤ ‖z‖ * ‖p‖ := by
  refine (norm_toLp_snd 2 _ _ (phase z p.snd)).trans_le ?_
  rw [norm_phase, mul_comm]
  exact mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ p) (norm_nonneg z)

variable {T : MetricFrame I M 4} {S : SpincBundle T} {g h : boundedGaugeGroup T} {C δ : ℝ≥0}

private theorem turnLp_mul_apply (f : Lp PairSpace 2 T.volume) :
    turnLp (g * h) f = turnLp g (turnLp h f) :=
  Lp.ext <| by
    filter_upwards [coeFn_turnLp (g * h) f, coeFn_turnLp g (turnLp h f), coeFn_turnLp h f]
      with x h1 h2 h3
    rw [h1, h2, h3]
    exact ofLp_injective 2 (Prod.ext rfl (phase_mul _ _ _))

/-- **Gauge transformations near one** act nearly as the identity on square-integrable pairs. -/
theorem norm_turnLp_sub_le (h0 : ∀ x, ‖(h.1 x : ℂ) - 1‖ ≤ δ) (f : Lp PairSpace 2 T.volume) :
    ‖turnLp h f - f‖ ≤ δ * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (turnLp h f) f, coeFn_turnLp h f] with x h1 h2
  rw [h1, Pi.sub_apply, h2, turnPair_sub]
  exact (norm_phasePair_le _ _).trans (mul_le_mul_of_nonneg_right (h0 x) (norm_nonneg _))

variable [BoundarylessManifold I M] [T2Space M]

private theorem turnJets_mul_apply (J : S.pairs.jets) :
    turnJets S (g * h) J = turnJets S g (turnJets S h J) := by
  refine MetricBundle.jets_induction (P := fun J => turnJets S (g * h) J =
    turnJets S g (turnJets S h J)) (isClosed_eq (turnJets S (g * h)).continuous
      ((turnJets S g).continuous.comp (turnJets S h).continuous)) (fun J w _ hJ => ?_) J
  refine Subtype.ext ((isJet_turnJets (g * h) hJ).eq ?_)
  have h1 (x : M) : turnPair (g.1 x) (turnPair (h.1 x) (w x)) = turnPair ((g * h).1 x) (w x) :=
    ofLp_injective 2 (Prod.ext rfl (phase_mul _ _ _).symm)
  exact funext h1 ▸ isJet_turnJets g (isJet_turnJets h hJ)

/-- **Gauge transformations near one** act nearly as the identity on pairs of class `L²_1`. -/
theorem norm_turnJets_sub_le (hC : S.pairs.IsEmbedded C) (h0 : ∀ x, ‖(h.1 x : ℂ) - 1‖ ≤ δ)
    (h4 : eLpNorm (gaugeForm T fun y => (h.1 y : ℂ)) 4 T.volume ≤ δ) (J : S.pairs.jets) :
    ‖turnJets S h J - J‖ ≤ (2 + C) * δ * ‖J‖ := by
  refine MetricBundle.jets_induction (P := fun J => ‖turnJets S h J - J‖ ≤ (2 + C) * δ * ‖J‖)
    (isClosed_le (((turnJets S h).continuous.sub continuous_id).norm)
      (continuous_const.mul continuous_norm)) (fun J w _ hJ => ?_) J
  have hd : MDifferentiable I 𝓘(ℝ, ℂ) fun y => (h.1 y : ℂ) := h.2.1.mdifferentiable (by simp)
  refine MetricBundle.norm_le_of_isParallelPairing (F := MetricBundle.trivial T ℂ)
    (isParallelPairing_phasePair S.isParallelPairing_phase) norm_phasePair_le hC
    (a := fun x => (h.1 x : ℂ) - 1) (MetricBundle.isSmooth_trivial.2 (h.2.1.sub contMDiff_const))
    h0 ?_ hJ ?_
  · rw [gradient_sub_one hd]
    exact (eLpNorm_congr_norm_ae (ae_of_all _ (norm_gradient_circle hd fun y =>
      (h.1 y).norm_coe))).trans_le h4
  · exact (funext fun x => turnPair_sub (h.1 x) (w x)) ▸ (isJet_turnJets h hJ).sub hJ

/-- **The action depends continuously on the gauge transformation.** -/
theorem exists_norm_turnJets_mul_sub_le (hC : S.pairs.IsEmbedded C) (g : boundedGaugeGroup T)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ h : boundedGaugeGroup T,
      (∀ x, ‖(h.1 x : ℂ) - 1‖ ≤ δ) → eLpNorm (gaugeForm T fun y => (h.1 y : ℂ)) 4 T.volume ≤ δ →
        ‖(turnJets S (g * h) : S.pairs.jets →L[ℝ] S.pairs.jets) - turnJets S g‖ ≤ ε ∧
          ∀ f, ‖turnLp (g * h) f - turnLp g f‖ ≤ ε * ‖f‖ := by
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ J, ‖turnJets S g J‖ ≤ K * ‖J‖ :=
    ⟨‖(turnJets S g : S.pairs.jets →L[ℝ] S.pairs.jets)‖, ContinuousLinearMap.opNorm_nonneg _,
      (turnJets S g : S.pairs.jets →L[ℝ] S.pairs.jets).le_opNorm⟩
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ δ * (K * (2 + C) + 1) = ε := by
    refine ⟨(ε / (K * (2 + C) + 1)).toNNReal, Real.toNNReal_pos.2 (by positivity), ?_⟩
    rw [Real.coe_toNNReal _ (by positivity), div_mul_cancel₀ _ (by positivity)]
  refine ⟨δ, hδ, fun h h0 h4 => ⟨ContinuousLinearMap.opNorm_le_bound _ hε.le fun J => ?_,
    fun f => ?_⟩⟩
  · show ‖turnJets S (g * h) J - turnJets S g J‖ ≤ ε * ‖J‖
    rw [turnJets_mul_apply, ← map_sub]
    refine (hK _).trans ((mul_le_mul_of_nonneg_left (norm_turnJets_sub_le hC h0 h4 J) hK0).trans ?_)
    rw [← hδε]
    linarith [mul_nonneg δ.coe_nonneg (norm_nonneg J)]
  · rw [turnLp_mul_apply, ← map_sub, LinearIsometryEquiv.norm_map]
    refine (norm_turnLp_sub_le h0 f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
    rw [← hδε]
    exact le_mul_of_one_le_right δ.2 (le_add_of_nonneg_left (by positivity))

end MonopoleKnot

end FurtherProofs
