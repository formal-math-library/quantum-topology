/-
Compactness of the solutions of perturbed equations on closed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ParameterLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.SmallBall
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.FamilyLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.OpenExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.QuietLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.UniformClose
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Charge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.EnergyComparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyConstants
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.RestrictLimit

/-!
# Solutions of perturbed equations on closed four-manifolds

The equations of a family on a closed four-manifold are considered for parameters in a compact set.
Let one gap serve for all solutions.  Then approximate solutions converge if their energy does not
concentrate at points.  It does not if the bundle has less charge than an instanton and the charge
off small sets is not too negative: off a point at which energy concentrates the charge would be
smaller by that of at least one instanton.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IsApproximateSolution.exists_isClose`: convergence
  without concentration.
* `FurtherProofs.InstantonKnot.QuaternionBundle.integral_energyDensity_stretch_le`: the energy for
  other metrics.
* `FurtherProofs.InstantonKnot.QuaternionBundle.le_setIntegral_chargeDensity`: the charge on a
  set.
* `FurtherProofs.InstantonKnot.Family.exists_subseq_isClose`: **compactness**.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal Real
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] in
/-- A closed manifold has no ends. -/
private theorem isEndSystem : IsEndSystem (fun _ : M => (0 : ℝ))
    (Empty.elim : Empty → T.End 𝓘(ℝ, ℝ)) where
  contMDiff := contMDiff_const
  isCompact_le R := (isClosed_le continuous_const continuous_const).isCompact
  apply_map := fun k => k.elim
  iUnion_target := by simp
  disjoint := fun k => k.elim

/-- **Approximate solutions without concentration** on a closed four-manifold converge, if one gap
serves for all of them. -/
theorem Perturbation.IsApproximateSolution.exists_isClose [Nonempty M] {P : Perturbation F}
    {𝓠 : Set (Perturbation F)} {τ : M → ℝ} {ε₀ : ℝ} {ι : Type*} {l : Ultrafilter ι}
    {A : ι → M → FormSpace} (hA : P.IsApproximateSolution 𝓠 τ ε₀ l A)
    (hE : ∀ (x : M) (δ : ℝ), 0 < δ → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal δ)
    {C : ℝ≥0} (hC : ∀ᶠ n in l, F.HasGap (A n) C) :
    ∃ B, F.IsSolution P.toFun B ∧ F.HasGap B (2 * C) ∧ ∀ δ > 0, ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup,
      T.IsClose ∅ (F.gaugeTransform g (A n)) B δ := by
  have hfr := T.finrank_eq
  have h := isEndSystem (T := T)
  -- the self-dual curvature is bounded
  obtain ⟨Λ, hΛ⟩ := hA.exists_forall
  replace hΛ (x : M) := hΛ x (hE x)
  have h1 : ∀ᶠ n in l, ∀ x i, ‖F.selfDualCurvature (A n) i x‖ ≤ Λ := by
    have h2 : ∀ᶠ n in l, ∀ x ∈ (univ : Set M), ∀ i, ‖F.selfDualCurvature (A n) i x‖ ≤ Λ := by
      refine isCompact_univ.induction_on (p := fun S => ∀ᶠ n in l, ∀ x ∈ S, ∀ i,
        ‖F.selfDualCurvature (A n) i x‖ ≤ Λ) (by simp) (fun S S' hS h => h.mono fun n hn x hx =>
          hn x (hS hx)) (fun S S' h h' => (h.and h').mono fun n hn x hx => hx.elim (hn.1 x)
            (hn.2 x)) fun x _ => ?_
      obtain ⟨V, hV, hn, -⟩ := hΛ x
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, hn⟩
    exact h2.mono fun n hn x => hn x (mem_univ x)
  -- the error tends to zero
  have h2 (p : ℝ≥0∞) (hp : p ∈ ({2, 12 / 5} : Set ℝ≥0∞)) :
      Tendsto (fun n => eLpNorm (P.equation (A n)) p T.volume) l (𝓝 0) := by
    have h3 : 1 ≤ p ∧ p ≠ ⊤ := by
      rcases hp with rfl | rfl
      · norm_num
      · refine ⟨?_, by finiteness⟩
        rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
        norm_num
    have h4 := PropertyP.tendsto_eLpNorm_restrict h3.1 h3.2 (isCompact_univ (X := M))
      fun x _ => (hΛ x).imp fun V hV => ⟨hV.1, hV.2.2 p hp⟩
    simpa only [Measure.restrict_univ] using h4
  obtain ⟨N, hN⟩ := F.imaginaryForms.exists_isCurvatureBound
  lift N to ℝ≥0 using hN.nonneg
  obtain ⟨S, hS⟩ := h.exists_isSobolevPiece_univ
  obtain ⟨χ, hχ⟩ := h.exists_isSlowCutoff
  obtain ⟨B, hB, hB0, ⟨D, hD⟩, hBC, hlim⟩ := P.exists_isClose_of_cauchy hfr hχ h.isExhaustion hN hS
    hA.isConnection (C₀ := C) (fun ε hε => QuaternionBundle.exists_gauge_of_isolated
      hA.isConnection hE finite_empty (fun x _ => ⟨Λ, (hΛ x).imp fun V hV => ⟨hV.1, hV.2.1⟩⟩)
      (fun ε hε => ⟨fun _ _ => 1, ∅, by simp [isCompact_univ], empty_subset _, {
        isOpen := isOpen_empty
        eventually_isSmoothAt := by simp
        isTame := by simp
        exists_eLpNorm_le := ⟨univ, univ_mem, by simp⟩
        exists_norm_le := ⟨univ, univ_mem, fun m _ n _ D _ hD => ⟨0, fun x hx => (hD hx).elim⟩⟩
        exists_enorm_le := ⟨∅, isCompact_empty, univ, univ_mem, by simp⟩ }⟩) hε)
    (.of_forall fun n => ⟨A n, .refl _, by
      obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
        (hA.isConnection n).1.continuous_norm.continuousOn
      exact ⟨K, fun x => by simpa using hK x (mem_univ x)⟩⟩)
    (h1.mono fun n hn => ⟨Λ, fun i x => hn x i⟩) hC h2
    (.of_forall fun n B w _ _ _ _ _ _ _ => by simp [cocompact_eq_bot])
  obtain ⟨L, hL⟩ := P.exists_norm_selfDualCurvature_le hB h.isCompact_le (R := 0)
    fun x _ => congrFun hB0 x
  obtain ⟨K, hK⟩ := P.exists_isSliceBound hN (F.imaginaryForms.isEmbedded hS) D L (2 * C)
  refine ⟨B, P.isSolution_iff.2 ⟨hB, hB0⟩, hBC, fun δ hδ => ?_⟩
  obtain ⟨η, hη, hc⟩ := P.exists_forall_isClose hfr hχ h (F' := fun k => k.elim)
    (fun k => k.elim) K Λ hδ
  obtain ⟨K', -, hn⟩ := hlim η (ENNReal.coe_pos.2 hη)
  filter_upwards [hn, h1, ENNReal.tendsto_nhds_zero.1 (h2 2 (by simp)) η (ENNReal.coe_pos.2 hη)]
    with n ⟨g, hg, hgB⟩ hn hn'
  have hAn := hA.isConnection n
  obtain ⟨v, hv, hvB⟩ := hc _ B (hAn.gaugeTransform hg) hB (hK B hD hL hBC)
    ((eLpNorm_congr_norm_ae (ae_of_all _ (P.norm_equation_gaugeTransform hAn hg))).trans_le hn')
    (by simp [hB0]) hgB.eLpNorm_le fun x i => by
      rw [QuaternionBundle.selfDualCurvature_gaugeTransform (hAn.1.isDiffAt x) (hg.1.isSmoothAt x)
        (QuaternionBundle.ne_zero_of_mem_gaugeGroup hg x)]
      simpa [hg.2 x] using hn x i
  exact ⟨g * v, mul_mem hg hv, by rwa [QuaternionBundle.gaugeTransform_mul hg hv]⟩

/-- All connections have the same charge. -/
private theorem integral_chargeDensity_eq {A : M → FormSpace} (hA : F.IsConnection A) :
    ∫ x, F.chargeDensity A x ∂T.volume = ∫ x, F.chargeDensity 0 x ∂T.volume := by
  have hi {A : M → FormSpace} (hA : F.IsConnection A) : Integrable (F.chargeDensity A) T.volume :=
    (QuaternionBundle.continuous_chargeDensity hA).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h := (QuaternionBundle.integral_chargeDensity_sub_eq_zero F.isConnection_zero hA
    (.of_compactSpace _)).2
  rwa [integral_sub (hi hA) (hi F.isConnection_zero), sub_eq_zero] at h

namespace QuaternionBundle

variable {G : T.Stretch} {A : M → FormSpace}

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
/-- The energy and the charge for another metric. -/
private theorem energyDensity_stretch (x : M) : (F.stretch G).energyDensity (G.components A) x =
    ‖F.theory.equation G A x‖ ^ 2 + 2 * (F.stretch G).chargeDensity (G.components A) x := by
  rw [energyDensity_eq]
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]

/-- **The charge bounds the energy** for all metrics. -/
theorem integral_energyDensity_stretch_le (hA : F.IsConnection A) {b : ℝ}
    (hb : ∀ x, ‖F.theory.equation G A x‖ ≤ b) :
    ∫ x, (F.stretch G).energyDensity (G.components A) x ∂(T.stretch G).volume ≤
      b ^ 2 * (T.stretch G).volume.real univ + 2 * ∫ x, F.chargeDensity 0 x ∂T.volume := by
  have hB := (F.isConnection_components G).2 hA
  have h1 : Integrable ((F.stretch G).chargeDensity (G.components A)) (T.stretch G).volume :=
    (continuous_chargeDensity hB).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 := integral_mono (μ := (T.stretch G).volume)
    ((continuous_energyDensity hB).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((integrable_const (b ^ 2)).add (h1.const_mul 2)) fun x => (energyDensity_stretch x).trans_le
      (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2) _)
  have h3 := setIntegral_chargeDensity_stretch G hA .univ
  rw [setIntegral_univ, setIntegral_univ, integral_chargeDensity_eq hA] at h3
  refine h2.trans_eq ?_
  rw [integral_add' (integrable_const _) (h1.const_mul 2), integral_const_mul, h3, integral_const,
    smul_eq_mul, mul_comm]

omit [T2Space M] in
/-- **The charge on a set** is bounded below by the self-dual curvature for any metric. -/
theorem le_setIntegral_chargeDensity (hA : F.IsConnection A) {b : ℝ}
    (hb : ∀ x, ‖F.theory.equation G A x‖ ≤ b) {U : Set M} (hU : MeasurableSet U) :
    -(b ^ 2 / 2 * (T.stretch G).volume.real U) ≤ ∫ x in U, F.chargeDensity A x ∂T.volume := by
  have h1 := setIntegral_mono (μ := (T.stretch G).volume) (s := U)
    (integrable_const (-(b ^ 2 / 2))).integrableOn
    ((continuous_chargeDensity ((F.isConnection_components G).2 hA)).integrable_of_hasCompactSupport
      (.of_compactSpace _)).integrableOn fun x => by
        linarith [energyDensity_stretch (F := F) (G := G) (A := A) x, pow_le_pow_left₀
          (norm_nonneg _) (hb x) 2, (F.stretch G).energyDensity_nonneg (G.components A) x]
  rw [setIntegral_const, smul_eq_mul] at h1
  rw [← setIntegral_chargeDensity_stretch G hA hU]
  linarith

end QuaternionBundle

namespace Family

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  {c : Λ → (M → FormSpace) → Φ} {l₀ : Λ} {b : ℝ}

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The charge of a solution bounds its energy. -/
private theorem energyDensity_le {z : Λ × (M → FormSpace)} (hz : (P.problem c).equation z = 0)
    (hb : ∀ x, ‖P.term z.1 z.2 x‖ ≤ b) (x : M) :
    (F.stretch (P.metric z.1)).energyDensity ((P.metric z.1).components z.2) x ≤
      b ^ 2 + 2 * (F.stretch (P.metric z.1)).chargeDensity ((P.metric z.1).components z.2) x := by
  have h2 : F.theory.equation (P.metric z.1) z.2 x = -P.term z.1 z.2 x :=
    eq_neg_of_add_eq_zero_left (congrFun hz x)
  rw [QuaternionBundle.energyDensity_stretch, h2, norm_neg]
  gcongr
  exact hb x

variable {ι : Type*} {l : Filter ι} {z : ι → Λ × (M → FormSpace)}

omit [T2Space M] in
/-- The charge bounds the energy for the limit of the metrics. -/
private theorem eventually_lintegral_le (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀))
    (hA : ∀ n, F.IsConnection (z n).2) (hz : ∀ n, (P.problem c).equation (z n) = 0)
    (hb : ∀ᶠ n in l, ∀ x, ‖P.term (z n).1 (z n).2 x‖ ≤ b) : ∀ᶠ n in l, ∀ U, MeasurableSet U →
      ∫⁻ x in U, ENNReal.ofReal ((F.stretch (P.metric l₀)).energyDensity
          ((P.metric l₀).components (z n).2) x) ∂(T.stretch (P.metric l₀)).volume ≤
        ENNReal.ofReal (16 * (b ^ 2 * (T.stretch (P.metric l₀)).volume.real U +
          ∫ x in U, F.chargeDensity (z n).2 x ∂T.volume)) ∧
      0 ≤ b ^ 2 * (T.stretch (P.metric l₀)).volume.real U +
        ∫ x in U, F.chargeDensity (z n).2 x ∂T.volume := by
  have hG := P.isSmoothFamily_metric
  filter_upwards [hl.eventually (hG.eventually_energyDensity_le F isCompact_univ l₀),
    hl.eventually (hG.eventually_volume_le isCompact_univ l₀), hb] with n h1 h2 hb U hU
  set G := P.metric (z n).1
  set B := G.components (z n).2
  obtain ⟨h3, h4⟩ := h2 U (subset_univ U) hU
  have hB : (F.stretch G).IsConnection B := (F.isConnection_components G).2 (hA n)
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable f (T.stretch G).volume :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h5 := energyDensity_le (hz n) hb
  have h6 : (T.stretch G).volume.real U ≤ 2 * (T.stretch (P.metric l₀)).volume.real U := by
    have h7 := h3 U
    rw [Measure.restrict_apply_self, Measure.smul_apply, Measure.restrict_apply_self,
      smul_eq_mul] at h7
    have h8 := ENNReal.toReal_mono (by finiteness) h7
    simpa [Measure.real, ENNReal.toReal_mul] using h8
  have h7 : ∫ x in U, (F.stretch G).energyDensity B x ∂(T.stretch G).volume ≤
      2 * (b ^ 2 * (T.stretch (P.metric l₀)).volume.real U +
        ∫ x in U, F.chargeDensity (z n).2 x ∂T.volume) := by
    rw [← QuaternionBundle.setIntegral_chargeDensity_stretch G (hA n) hU]
    have h8 : ∫ x in U, (F.stretch G).energyDensity B x ∂(T.stretch G).volume ≤
        ∫ x in U, (b ^ 2 + 2 * (F.stretch G).chargeDensity B x) ∂(T.stretch G).volume :=
      integral_mono (hi (QuaternionBundle.continuous_energyDensity hB)).restrict
        (hi (by have := QuaternionBundle.continuous_chargeDensity hB; fun_prop)).restrict h5
    rw [integral_add (integrable_const _) ((hi (QuaternionBundle.continuous_chargeDensity
      hB)).restrict.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul] at h8
    nlinarith [sq_nonneg b]
  have h8 : 0 ≤ ∫ x in U, (F.stretch G).energyDensity B x ∂(T.stretch G).volume :=
    integral_nonneg fun x => (F.stretch G).energyDensity_nonneg B x
  refine ⟨?_, by linarith⟩
  calc _ ≤ ∫⁻ x in U, ENNReal.ofReal (4 * (F.stretch G).energyDensity B x)
          ∂(T.stretch (P.metric l₀)).volume := lintegral_mono fun x =>
            ENNReal.ofReal_le_ofReal (h1 x (mem_univ x) _ ((hA n).1.isSmoothAt x)).2
    _ ≤ 2 * ∫⁻ x in U, ENNReal.ofReal (4 * (F.stretch G).energyDensity B x)
          ∂(T.stretch G).volume := by
        refine (lintegral_mono' h4 le_rfl).trans_eq ?_
        rw [lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal (8 * ∫ x in U, (F.stretch G).energyDensity B x ∂(T.stretch G).volume) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((hi (QuaternionBundle.continuous_energyDensity hB)).restrict.const_mul 4)
          (ae_of_all _ fun x => mul_nonneg zero_le_four ((F.stretch G).energyDensity_nonneg B x)),
          integral_const_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
          ← mul_assoc]
        norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

variable [FiniteDimensional ℝ Λ] {𝓁 : Ultrafilter ι}

/-- Solutions for parameters which converge are approximate solutions for the limit. -/
private theorem exists_isApproximateSolution (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀))
    (hA : ∀ n, F.IsConnection (z n).2) (hz : ∀ n, (P.problem c).equation (z n) = 0)
    {Q : Perturbation (F.stretch (P.metric l₀))} (hQ : Q.toFun = (P.rebase l₀).term l₀) {ε : ℝ}
    (hε : 0 < ε) :
    Q.IsApproximateSolution {Q} (fun _ => 0) ε l fun n => (P.metric l₀).components (z n).2 := by
  obtain ⟨b, hb⟩ := P.exists_norm_term_le l₀
  refine P.isApproximateSolution hQ hl hA hε ⟨(16 * (b ^ 2 * (T.stretch (P.metric l₀)).volume.real
    univ + ∫ x, F.chargeDensity 0 x ∂T.volume)).toNNReal, ?_⟩
    ⟨0, fun t => .of_forall fun n => ⟨Q, rfl, fun x hx => (lt_irrefl _ hx).elim⟩⟩
    fun x => ⟨univ, univ_mem, fun δ hδ => .of_forall fun n y _ => ?_,
      .inr (.of_forall fun n y _ => congrFun (hz n) y)⟩
  · filter_upwards [eventually_lintegral_le hl hA hz ((hl.eventually hb).mono fun n hn =>
      hn _ (hA n))] with n hn
    have h1 := (hn univ .univ).1
    rw [setIntegral_univ, integral_chargeDensity_eq (hA n), Measure.restrict_univ] at h1
    refine le_of_eq_of_le ?_ h1
    simp only [QuaternionBundle.endDensity, lt_self_iff_false, if_false]
  · exact (norm_eq_zero.2 (congrFun (hz n) y)).trans_le hδ.le

variable [PreconnectedSpace M] {δ : ℝ}

/-- **No energy concentrates at a point.** -/
private theorem exists_lintegral_le (hT : ∀ k, T.source k ≠ univ)
    (hδ : ∫ x, F.chargeDensity 0 x ∂T.volume + δ < 2 * π ^ 2)
    (hl : Tendsto (fun n => (z n).1) 𝓁 (𝓝 l₀)) (hA : ∀ n, F.IsConnection (z n).2)
    (hz : ∀ n, (P.problem c).equation (z n) = 0) (x : M)
    (hx : ∃ V ∈ 𝓝 x, ∀ n, ∀ Z ⊆ V, MeasurableSet Z →
      -δ ≤ ∫ y in Zᶜ, F.chargeDensity (z n).2 y ∂T.volume) {η : ℝ} (hη : 0 < η) :
    ∃ V ∈ 𝓝 x, ∀ᶠ n in 𝓁, ∫⁻ y in V, ENNReal.ofReal ((F.stretch (P.metric l₀)).energyDensity
      ((P.metric l₀).components (z n).2) y) ∂(T.stretch (P.metric l₀)).volume ≤
        ENNReal.ofReal η := by
  have : Nonempty M := ⟨x⟩
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  set G := P.metric l₀
  set F₀ := F.stretch G
  set μ := (T.stretch G).volume
  set q := ∫ x, F.chargeDensity 0 x ∂T.volume
  have hB (n : ι) : F₀.IsConnection (G.components (z n).2) := (F.isConnection_components G).2 (hA n)
  obtain ⟨Q, -, hQ, -⟩ := (P.rebase l₀).exists_perturbation l₀
  obtain ⟨ε₁, hε₁, hc⟩ := exists_isConcentration F₀ fun _ => 0
  have happ := exists_isApproximateSolution (l := (𝓁 : Filter ι)) hl hA hz hQ hε₁
  obtain ⟨S, hS⟩ := hc ε₁ ⟨hε₁, le_rfl⟩ happ
  obtain ⟨Λ', hΛ⟩ := happ.exists_forall
  obtain ⟨b, hb⟩ := P.exists_norm_term_le l₀
  obtain ⟨V₀, hV₀, hV⟩ := hx
  set s := min (η / 32) 1
  have hs : 0 < s := lt_min (by positivity) one_pos
  obtain ⟨V₁, hV₁, hV₁'⟩ := (T.stretch G).exists_volume_le x
    (ε := ENNReal.ofReal (s / (b ^ 2 + 1))) (ENNReal.ofReal_pos.2 (by positivity))
  obtain ⟨Z, hZ, hZc, hZV, hZn⟩ := QuaternionBundle.exists_eventually_abs_charge_compl_le (F := F₀)
    (l := (𝓁 : Filter ι)) T.finrank_eq hB (k := T.index x) (x := ⟨x, T.mem_source_index x⟩)
    (V := (S \ {x})ᶜ ∩ (V₀ ∩ V₁))
    (hasOuterExtension_opens (fun h => hT _ (congrArg SetLike.coe h)) _)
    (hS.exists_lintegral_sdiff_le x)
    (inter_mem ((hS.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
      (inter_mem hV₀ hV₁))
    (fun y hy hyx => (hΛ y (hS.exists_lintegral_le y fun h => hy.1 ⟨h, hyx⟩)).imp
      fun V hV => ⟨hV.1, hV.2.1⟩)
    (lt_min hs (by linarith : 0 < (2 * π ^ 2 - q - δ) / 2))
  refine ⟨Z, hZ, ?_⟩
  filter_upwards [hZn, eventually_lintegral_le hl hA hz ((hl.eventually hb).mono fun n hn =>
    hn _ (hA n))] with n ⟨m, hm⟩ hn
  have hci : Integrable (F.chargeDensity (z n).2) T.volume :=
    (QuaternionBundle.continuous_chargeDensity (hA n)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h1 := integral_add_compl hZc.measurableSet hci
  rw [integral_chargeDensity_eq (hA n)] at h1
  rw [QuaternionBundle.setIntegral_chargeDensity_stretch G (hA n) hZc.measurableSet.compl,
    show ∫ y, F₀.chargeDensity 0 y ∂μ = q by
      have h2 := QuaternionBundle.setIntegral_chargeDensity_stretch G F.isConnection_zero .univ
      have h3 : G.components (0 : M → FormSpace) = 0 := funext fun y => PiLp.ext fun i => by
        simp [MetricFrame.Stretch.components_apply]
      rwa [setIntegral_univ, setIntegral_univ, h3] at h2] at hm
  have h2 := hV n Z (hZV.trans (inter_subset_right.trans inter_subset_left)) hZc.measurableSet
  obtain ⟨h3, h4⟩ := hn Z hZc.measurableSet
  set a := ∫ y in Z, F.chargeDensity (z n).2 y ∂T.volume
  have h5 := abs_le.1 (hm.trans (min_le_left _ _))
  have h6 := abs_le.1 (hm.trans (min_le_right _ _))
  have h7 : b ^ 2 * μ.real Z ≤ s := by
    have h9 : μ.real Z ≤ s / (b ^ 2 + 1) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono (hZV.trans (inter_subset_right.trans inter_subset_right))).trans hV₁')
    calc _ ≤ (b ^ 2 + 1) * (s / (b ^ 2 + 1)) := by gcongr; linarith
      _ = s := by field_simp
  have h8 : m = 0 := by
    by_contra! h8
    have hπ : 1 < π ^ 2 := one_lt_pow₀ (by linarith [Real.pi_gt_three]) two_ne_zero
    have hs1 : s ≤ 1 := min_le_right _ _
    rcases h8.lt_or_gt with h8 | h8
    · have h9 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h8
      nlinarith
    · have h9 : (1 : ℝ) ≤ m := by exact_mod_cast h8
      nlinarith
  rw [h8, Int.cast_zero, mul_zero, add_zero] at h5
  refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith [min_le_left (η / 32) 1]

/-- **The limit** along an ultrafilter. -/
private theorem exists_limit [Nonempty M] (hT : ∀ k, T.source k ≠ univ)
    (hδ : ∫ x, F.chargeDensity 0 x ∂T.volume + δ < 2 * π ^ 2)
    (hl : Tendsto (fun n => (z n).1) 𝓁 (𝓝 l₀)) (hA : ∀ n, F.IsConnection (z n).2)
    (hz : ∀ n, (P.problem c).equation (z n) = 0)
    (h : ∀ x, ∃ V ∈ 𝓝 x, ∀ n, ∀ Z ⊆ V, MeasurableSet Z →
      -δ ≤ ∫ y in Zᶜ, F.chargeDensity (z n).2 y ∂T.volume) {C : ℝ≥0}
    (hC : ∀ n, F.HasGap (z n).2 C) :
    ∃ B, F.IsConnection B ∧ (P.problem c).equation (l₀, B) = 0 ∧ ∀ ε > 0, ∀ᶠ n in 𝓁,
      ∃ g ∈ F.gaugeGroup, T.IsClose ∅ (F.gaugeTransform g (z n).2) B ε := by
  set G := P.metric l₀ with hG
  obtain ⟨Q, -, hQ, -⟩ := (P.rebase l₀).exists_perturbation l₀
  obtain ⟨D, hD⟩ := MetricBundle.exists_eventually_isJetField_forms P.isSmoothFamily_metric
    P.isCompact_core (fun l x => P.metric_eq_one l) l₀ F.toMetricBundle
  obtain ⟨hY, hZ⟩ := hD.self_of_nhds
  have hC' (n : ι) : (F.stretch G).HasGap (G.components (z n).2) (D * (C * (D * D))) :=
    fun φ hφ => by
      have h1 := (hC n φ ⟨hφ.isSmooth, hφ.hasCompactSupport, hφ.re_eq_zero⟩).trans
        (mul_le_mul_right (QuaternionBundle.eLpNorm_covForm_le_of_stretch hZ φ) _)
      refine (PropertyP.eLpNorm_le_mul_of_le_smul hY.volume_le hY.one_le one_le_two _).trans
        ((mul_le_mul_right h1 _).trans_eq ?_)
      push_cast
      ring
  obtain ⟨B, hB, -, hlim⟩ := (exists_isApproximateSolution hl hA hz hQ one_pos).exists_isClose
    (fun x η hη => exists_lintegral_le hT hδ hl hA hz x (h x) hη) (.of_forall hC')
  obtain ⟨B, rfl⟩ : ∃ A, B = G.components A := ⟨_, (G.components_components_inv B).symm⟩
  obtain ⟨a, ha, haB⟩ := G.exists_isClose P.isCompact_core fun _ => P.metric_eq_one l₀
  have ha0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha.ne'
  refine ⟨B, (F.isConnection_components G).1 hB.isConnection, funext fun x =>
    (P.equation_components hQ B x).symm.trans (congrFun (Perturbation.isSolution_iff.1 hB).2 x),
    fun ε hε => ?_⟩
  filter_upwards [hlim (ε / a) (ENNReal.div_pos hε.ne' ENNReal.coe_ne_top)] with n ⟨g, hg, hn⟩
  rw [F.gaugeTransform_components G] at hn
  exact ⟨g, hg, (haB _ _ _ hn).mono subset_rfl
    (ENNReal.mul_div_cancel ha0 ENNReal.coe_ne_top).le⟩

/-- **Solutions of perturbed equations** on a closed four-manifold are compact up to gauge
equivalence, if one gap serves for all of them and if the charge off small sets is at least `-δ`,
where the charge of the bundle and `δ` are together less than the charge of an instanton. -/
theorem exists_subseq_isClose [Nonempty M] (hT : ∀ k, T.source k ≠ univ)
    (hδ : ∫ x, F.chargeDensity 0 x ∂T.volume + δ < 2 * π ^ 2) {K : Set Λ} (hK : IsCompact K)
    {z : ℕ → Λ × (M → FormSpace)} (hl : ∀ n, (z n).1 ∈ K) (hA : ∀ n, F.IsConnection (z n).2)
    (hz : ∀ n, (P.problem c).equation (z n) = 0)
    (h : ∀ x, ∃ V ∈ 𝓝 x, ∀ n, ∀ Z ⊆ V, MeasurableSet Z →
      -δ ≤ ∫ y in Zᶜ, F.chargeDensity (z n).2 y ∂T.volume) {C : ℝ≥0}
    (hC : ∀ n, F.HasGap (z n).2 C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z₀ : Λ × (M → FormSpace), z₀.1 ∈ K ∧ F.IsConnection z₀.2 ∧
      (P.problem c).equation z₀ = 0 ∧ Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z₀.1) ∧
        ∀ ε > 0, ∀ᶠ n in atTop, ∃ g ∈ F.gaugeGroup,
          T.IsClose ∅ (F.gaugeTransform g (z (φ n)).2) z₀.2 ε := by
  let 𝓁 : Ultrafilter ℕ := .of atTop
  obtain ⟨t, ht, hlt⟩ := hK.ultrafilter_le_nhds' (𝓁.map fun n => (z n).1)
    (Ultrafilter.mem_map.2 (univ_mem' hl))
  obtain ⟨B, hB, hB0, hlim⟩ := exists_limit (𝓁 := 𝓁) hT hδ hlt hA hz h hC
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_frequently (P := fun k n =>
    dist (z n).1 t ≤ 1 / (k + 1) ∧ ∃ g ∈ F.gaugeGroup,
      T.IsClose ∅ (F.gaugeTransform g (z n).2) B (ENNReal.ofReal (1 / (k + 1)))) fun k => by
      have h2 : (0 : ℝ) < 1 / (k + 1) := by positivity
      have h3 : ∀ᶠ n in 𝓁, dist (z n).1 t ≤ 1 / (k + 1) := hlt (Metric.closedBall_mem_nhds t h2)
      exact (h3.and (hlim _ (ENNReal.ofReal_pos.2 h2))).frequently.filter_mono
        (Ultrafilter.of_le atTop)
  refine ⟨φ, hφ, (t, B), ht, hB, hB0, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero
    (fun _ => dist_nonneg) (fun n => (h1 n).1) h0), fun ε hε => ?_⟩
  have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
  rw [ENNReal.ofReal_zero] at h2
  filter_upwards [h2.eventually_le_const hε] with n hn
  obtain ⟨g, hg, h3⟩ := (h1 n).2
  exact ⟨g, hg, h3.mono subset_rfl hn⟩

end Family

end FurtherProofs.InstantonKnot
