/-
Jets of class `L²_1` on framed manifolds of any dimension: supports, approximation, cut-offs and
compactness.
-/
import Canon.Lemmas.Manifold.JetCutoff
import Canon.Lemmas.Manifold.SobolevEmbedding.Rellich
import Canon.Lemmas.SeibergWitten.Compactness.MeanConvergence
import Canon.Lemmas.SeibergWitten.CubeLinearization
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Spaces

/-!
# Jets of class `L²_1`

On a framed manifold without boundary, of any dimension and compact or not, the jets of class
`L²_1` with values in a finite-dimensional space `V` form the space
`Manifold.frameSobolevJets V he`.  A jet with compact support is a limit of jets of smooth
functions with compact support near it, every jet is a limit of its cut-offs, and the value of a
jet on a compact piece depends compactly on the jet.

## Main definition

* `FurtherProofs.PropertyP.supportedJets`: the jets that vanish outside a set.

## Main results

* `FurtherProofs.PropertyP.exists_jet_of_hasCompactSupport`: jets of smooth functions.
* `FurtherProofs.PropertyP.exists_seq_smooth_tendsto`: approximation by smooth functions.
* `FurtherProofs.PropertyP.tendsto_jetSmul`: jets are limits of their cut-offs.
* `FurtherProofs.PropertyP.isCompactOperator_jetValue_jetSmul`: Rellich on a compact piece.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Module Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable (V) in
/-- The jets which vanish outside a set. -/
def supportedJets (he : IsLocalFrameOn I E ∞ e univ) (S : Set M) :
    Submodule ℝ ↥(frameSobolevJets V he) where
  carrier := {J | ∀ᵐ x ∂frameVolume e, x ∉ S → J.1 x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (V × (ι → V)) 2 (frameVolume e)] with x hx _ using hx
  add_mem' := fun {J K} hJ hK => by
    filter_upwards [hJ, hK, Lp.coeFn_add J.1 K.1] with x h1 h2 h3 hx
    rw [Submodule.coe_add, h3, Pi.add_apply, h1 hx, h2 hx, add_zero]
  smul_mem' := fun c J hJ => by
    filter_upwards [hJ, Lp.coeFn_smul c J.1] with x h1 h2 hx
    rw [Submodule.coe_smul, h2, Pi.smul_apply, h1 hx, smul_zero]

/-- The jets which vanish outside a set, pointwise. -/
theorem mem_supportedJets {S : Set M} {J : ↥(frameSobolevJets V he)} :
    J ∈ supportedJets V he S ↔ ∀ᵐ x ∂frameVolume e, x ∉ S → J.1 x = 0 := Iff.rfl

/-- Jets with support in a smaller set. -/
theorem supportedJets_mono {S S' : Set M} (h : S ⊆ S') :
    supportedJets V he S ≤ supportedJets V he S' := fun J hJ => by
  filter_upwards [mem_supportedJets.1 hJ] with x hx hxS using hx fun hx' => hxS (h hx')

/-- A smooth function with compact support has a jet. -/
theorem exists_jet_of_hasCompactSupport [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {F : M → V}
    (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) (hFc : HasCompactSupport F) :
    ∃ J : ↥(frameSobolevJets V he),
      ∀ᵐ x ∂frameVolume e, J.1 x = (F x, fun i => frameDeriv e i F x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hc : Continuous fun x => ((F x, fun i => frameDeriv e i F x) : V × (ι → V)) :=
    hF.continuous.prodMk (continuous_pi fun i => continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hF.of_le (by simp)) le_rfl)
  have hcs : HasCompactSupport fun x => ((F x, fun i => frameDeriv e i F x) : V × (ι → V)) :=
    HasCompactSupport.intro hFc fun x hx => Prod.ext
      (show F x = 0 from image_eq_zero_of_notMem_tsupport hx)
      (funext fun i => frameDeriv_eq_zero_of_notMem_tsupport e i hx)
  exact ⟨sobolevJetOf he _ (hc.memLp_of_hasCompactSupport hcs)
      fun i => isWeakFrameDeriv_frameDeriv he i (hF.of_le (by simp)),
    sobolevJetOf_ae he _ _ _⟩

variable [T2Space M]

/-- A jet vanishing outside a compact set has representatives vanishing there. -/
theorem exists_rep_of_supportedJets {K : Set M} (hK : IsCompact K) {J : ↥(frameSobolevJets V he)}
    (hJ : J ∈ supportedJets V he K) :
    ∃ (f : M → V) (g : ι → M → V), MemLp f 2 (frameVolume e) ∧
      (∀ i, MemLp (g i) 2 (frameVolume e)) ∧ (∀ i, IsWeakFrameDeriv he i f (g i)) ∧
      (∀ x ∉ K, f x = 0) ∧ (∀ i, ∀ x ∉ K, g i x = 0) ∧
      ∀ᵐ x ∂frameVolume e, J.1 x = (f x, fun i => g i x) := by
  refine ⟨K.indicator fun x => (J.1 x).1, fun i => K.indicator fun x => (J.1 x).2 i,
    ((ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' (Lp.memLp J.1)).indicator
      hK.isClosed.measurableSet,
    fun i => ((ContinuousLinearMap.proj i ∘L ContinuousLinearMap.snd ℝ V (ι → V)).comp_memLp'
      (Lp.memLp J.1)).indicator hK.isClosed.measurableSet, fun i => (J.2 i).congr ?_ ?_,
    fun x hx => indicator_of_notMem hx _, fun i x hx => indicator_of_notMem hx _, ?_⟩
  · filter_upwards [mem_supportedJets.1 hJ] with x hx
    by_cases h : x ∈ K
    · rw [indicator_of_mem h]
    · simp [indicator_of_notMem h, hx h]
  · filter_upwards [mem_supportedJets.1 hJ] with x hx
    by_cases h : x ∈ K
    · rw [indicator_of_mem h]
    · simp [indicator_of_notMem h, hx h]
  · filter_upwards [mem_supportedJets.1 hJ] with x hx
    by_cases h : x ∈ K
    · simp [indicator_of_mem h]
    · simp only [indicator_of_notMem h, hx h]
      rfl

variable [SigmaCompactSpace M]

/-- Approximation by smooth functions supported in an open set. -/
theorem exists_approx {U K : Set M} {f : M → V} {g : ι → M → V}
    (he : IsLocalFrameOn I E ∞ e univ) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : MemLp f 2 (frameVolume e)) (hg : ∀ i, MemLp (g i) 2 (frameVolume e))
    (hfg : ∀ i, IsWeakFrameDeriv he i f (g i)) (hf0 : ∀ x ∉ K, f x = 0)
    (hg0 : ∀ i, ∀ x ∉ K, g i x = 0) :
    ∃ w : ℕ → M → V, (∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (w n)) ∧ (∀ n, HasCompactSupport (w n)) ∧
      (∀ n, tsupport (w n) ⊆ U) ∧ ConvergesInMean 2 (frameVolume e) w f ∧
      ∀ i, ConvergesInMean 2 (frameVolume e) (fun n => frameDeriv e i (w n)) (g i) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨θ, hθ1, hθ0, hθI⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed hKL
  obtain ⟨v, hv, hvc, hv2, hdv⟩ :=
    SobolevEmbedding.exists_seq_contMDiff_tendsto_of_compact he hK hf hg hfg hf0 hg0
  have hθv : ∀ n, tsupport (fun x => θ x • v n x) ⊆ L := fun n =>
    closure_minimal (fun x hx => by_contra fun hxL => hx (by simp [hθ0 x hxL])) hL.isClosed
  have hw : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ fun x => θ x • v n x := fun n => θ.contMDiff.smul (hv n)
  have hwc : ∀ n, HasCompactSupport fun x => θ x • v n x := fun n => hL.of_isClosed_subset
    (isClosed_tsupport _) (hθv n)
  have hmem : ∀ {a : M → V}, Continuous a → HasCompactSupport a → MemLp a 2 (frameVolume e) :=
    fun ha hac => ha.memLp_of_hasCompactSupport hac
  have hdc : ∀ n i, Continuous (frameDeriv e i (v n)) := fun n i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hv n) (by simp)
  have hθK : ∀ x ∈ K, (θ : M → ℝ) =ᶠ[𝓝 x] fun _ => 1 := fun x hx =>
    hθ1.filter_mono (nhds_le_nhdsSet hx)
  have hθd : ∀ i, Continuous (frameDeriv e i θ) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous θ.contMDiff
      (by simp)
  refine ⟨fun n x => θ x • v n x, hw, hwc, fun n => (hθv n).trans hLU,
    ⟨fun n => hmem (hw n).continuous (hwc n), hf, ?_⟩, fun i => ⟨fun n => hmem
      (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous (hw n)
        (by simp)) (hasCompactSupport_frameDeriv e i (hwc n)), hg i, ?_⟩⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv2 (fun n => zero_le)
      fun n => eLpNorm_mono fun x => ?_
    show ‖θ x • v n x - f x‖ ≤ ‖v n x - f x‖
    by_cases hx : x ∈ K
    · rw [(hθK x hx).self_of_nhds, one_smul]
    · rw [hf0 x hx, sub_zero, sub_zero, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_eq_abs, abs_of_nonneg (hθI x).1]; exact (hθI x).2)
  · obtain ⟨C, hC⟩ := (hasCompactSupport_frameDeriv e i (HasCompactSupport.intro hL hθ0)
      ).exists_bound_of_continuous (hθd i)
    have hlim : Tendsto (fun n => eLpNorm (frameDeriv e i (v n) - g i) 2 (frameVolume e) +
        ENNReal.ofReal C * eLpNorm (v n - f) 2 (frameVolume e)) atTop (𝓝 0) := by
      simpa using (hdv i).add (ENNReal.Tendsto.const_mul hv2 (Or.inr ENNReal.ofReal_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => zero_le)
      fun n => ?_
    have heq : (fun x => frameDeriv e i (fun y => θ y • v n y) x) - g i =
        (fun x => θ x • (frameDeriv e i (v n) x - g i x)) +
          fun x => frameDeriv e i θ x • (v n x - f x) := funext fun x => by
      simp only [Pi.sub_apply, Pi.add_apply, smul_sub]
      rw [frameDeriv_fun_smul e i (θ.contMDiff.mdifferentiableAt (by simp))
        ((hv n).mdifferentiableAt (by simp))]
      by_cases hx : x ∈ K
      · have h0 : frameDeriv e i θ x = 0 := by
          unfold frameDeriv
          rw [(hθK x hx).mfderiv_eq, mfderiv_const]
          rfl
        simp [h0, (hθK x hx).self_of_nhds]
      · simp [hf0 x hx, hg0 i x hx]
    show eLpNorm ((fun x => frameDeriv e i (fun y => θ y • v n y) x) - g i) 2 _ ≤ _
    rw [heq]
    refine (eLpNorm_add_le (θ.contMDiff.continuous.aestronglyMeasurable.smul
      ((hdc n i).aestronglyMeasurable.sub (hg i).1))
      ((hθd i).aestronglyMeasurable.smul ((hv n).continuous.aestronglyMeasurable.sub hf.1))
      one_le_two).trans (add_le_add (eLpNorm_mono fun x => ?_) ?_)
    · simp only [Pi.smul_apply', Pi.sub_apply, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_eq_abs, abs_of_nonneg (hθI x).1]; exact (hθI x).2)
    · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => by
        simp only [Pi.smul_apply', Pi.sub_apply, norm_smul]
        exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)) _

omit [BoundarylessManifold I M] [FiniteDimensional ℝ V] [T2Space M] [SigmaCompactSpace M] in
/-- A linear map on jets passes to limits in mean. -/
theorem convergesInMean_jetMap {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V × (ι → V) →L[ℝ] W) {w : ℕ → M → V} {dw : ι → ℕ → M → V} {f : M → V} {g : ι → M → V}
    (hw : ConvergesInMean 2 (frameVolume e) w f)
    (hdw : ∀ i, ConvergesInMean 2 (frameVolume e) (dw i) (g i)) :
    ConvergesInMean 2 (frameVolume e) (fun n x => L (w n x, fun i => dw i n x))
      fun x => L (f x, fun i => g i x) := by
  classical
  have hL : ∀ (a : V) (b : ι → V), L (a, b) = (L ∘L ContinuousLinearMap.inl ℝ V _) a +
      ∑ i, (L ∘L ContinuousLinearMap.inr ℝ V _ ∘L ContinuousLinearMap.single ℝ _ i) (b i) := by
    intro a b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearMap.single_apply, ← map_sum, ← map_add]
    refine congrArg L (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.snd_sum, zero_add]
      exact (Finset.univ_sum_single b).symm
  have hsum : ∀ s : Finset ι, ConvergesInMean 2 (frameVolume e)
      (fun n x => ∑ i ∈ s,
        (L ∘L ContinuousLinearMap.inr ℝ V _ ∘L ContinuousLinearMap.single ℝ _ i) (dw i n x))
      fun x => ∑ i ∈ s,
        (L ∘L ContinuousLinearMap.inr ℝ V _ ∘L ContinuousLinearMap.single ℝ _ i) (g i x) := by
    intro s
    refine Finset.induction_on s ?_ fun i s hi ih => ?_
    · simpa using ConvergesInMean.const (p := 2) (ν := frameVolume e) (f := fun _ => (0 : W))
        MemLp.zero
    · simp only [Finset.sum_insert hi]
      exact ((hdw i).clm _).add ih
  refine ((hw.clm (L ∘L ContinuousLinearMap.inl ℝ V _)).add (hsum Finset.univ)).congr
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact (hL _ _).symm
  · exact (hL _ _).symm

/-- **A jet with compact support in an open set is a limit of jets of smooth functions with compact
support there.** -/
theorem exists_seq_smooth_tendsto {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {J : ↥(frameSobolevJets V he)} (hJ : J ∈ supportedJets V he K) :
    ∃ (Jn : ℕ → ↥(frameSobolevJets V he)) (w : ℕ → M → V),
      (∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (w n)) ∧ (∀ n, HasCompactSupport (w n)) ∧
      (∀ n, tsupport (w n) ⊆ U) ∧
      (∀ n, ∀ᵐ x ∂frameVolume e, (Jn n).1 x = (w n x, fun i => frameDeriv e i (w n) x)) ∧
      Tendsto Jn atTop (𝓝 J) := by
  obtain ⟨f, g, hf, hg, hfg, hf0, hg0, hJfg⟩ := exists_rep_of_supportedJets hK hJ
  obtain ⟨w, hw, hwc, hwU, hw2, hdw⟩ := exists_approx he hU hK hKU hf hg hfg hf0 hg0
  choose Jn hJn using fun n => exists_jet_of_hasCompactSupport he (hw n) (hwc n)
  have h := convergesInMean_jetMap (ContinuousLinearMap.id ℝ (V × (ι → V))) hw2 hdw
  refine ⟨Jn, w, hw, hwc, hwU, hJn, ?_⟩
  rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine h.2.2.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [hJn n, hJfg] with x h1 h2
  simp only [Pi.sub_apply, ContinuousLinearMap.id_apply, h1, h2]

omit [SigmaCompactSpace M] in
/-- **Jets are limits of their cut-offs.** -/
theorem tendsto_jetSmul {θ : ℕ → M → ℝ} {C : ℝ} (hθ : ∀ n, IsBoundedCutoff e (θ n))
    (hb : ∀ n x, |θ n x| ≤ 1 ∧ ∀ i, |frameDeriv e i (θ n) x| ≤ C)
    (h1 : ∀ x, ∀ᶠ n in atTop, θ n =ᶠ[𝓝 x] fun _ => 1) (J : ↥(frameSobolevJets V he)) :
    Tendsto (fun n => jetSmul he (hθ n) J) atTop (𝓝 J) := by
  set ν := frameVolume e
  set C' := max C 0
  rw [tendsto_subtype_rng]
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_
  have hmem : ∀ n, MemLp (fun x => (jetSmul he (hθ n) J).1 x - J.1 x) 2 ν := fun n =>
    (Lp.memLp _).sub (Lp.memLp _)
  have hint : ∀ n, eLpNorm (fun x => (jetSmul he (hθ n) J).1 x - J.1 x) 2 ν =
      ENNReal.ofReal (√(∫ x, ‖(jetSmul he (hθ n) J).1 x - J.1 x‖ ^ 2 ∂ν)) := fun n => by
    rw [(hmem n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
      Real.sqrt_eq_rpow]
    simp
  have hlim : Tendsto (fun n => ∫ x, ‖(jetSmul he (hθ n) J).1 x - J.1 x‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero M ℝ]
    refine tendsto_integral_of_dominated_convergence
      (fun x => ((2 + C') * ‖J.1 x‖) ^ 2) (fun n => (hmem n).1.norm.pow 2)
      (((Lp.memLp J.1).norm.const_mul _).integrable_sq) (fun n => ?_) ?_
    · filter_upwards [coeFn_jetSmul he (hθ n) J] with x hx
      rw [hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      have hs : ‖θ n x • (J.1 x).1‖ ≤ ‖J.1 x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hb n x).1).trans (norm_fst_le _)
      have hC' : 0 ≤ C' := le_max_right _ _
      rw [add_mul, two_mul, add_right_comm]
      refine add_le_add (norm_prod_le_iff.2 ⟨hs.trans (le_add_of_nonneg_right (by positivity)),
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩) le_rfl
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hb n x).1).trans
          ((norm_le_pi_norm _ i).trans (norm_snd_le _))
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (((hb n x).2 i).trans (le_max_left _ _)) (norm_fst_le _) (norm_nonneg _)
          hC'
    · filter_upwards [ae_all_iff.2 fun n => coeFn_jetSmul he (hθ n) J] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1 x] with n hn
      have h0 : ∀ i, frameDeriv e i (θ n) x = 0 := fun i => by
        unfold frameDeriv
        rw [hn.mfderiv_eq, mfderiv_const]
        rfl
      simp [hx n, h0, hn.self_of_nhds]
  have h2 := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp hlim)
  simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at h2
  exact h2.congr fun n => (hint n).symm

/-- A bounded sequence of jets has, cut off by a function with compact support, a subsequence
with convergent values. -/
private theorem exists_subseq_tendsto_jetValue {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθc : HasCompactSupport θ) {J : ℕ → ↥(frameSobolevJets V he)} (hJ1 : ∀ n, ‖J n‖ < 1) :
    ∃ (φ : ℕ → ℕ) (G : Lp V 2 (frameVolume e)), StrictMono φ ∧
      Tendsto (fun n => jetValue he V (jetSmul he hθ (J (φ n)))) atTop (𝓝 G) := by
  set S := jetSmul (V := V) he hθ
  set A : ℝ≥0 := ‖S‖₊
  set f : ℕ → M → V := fun n => (tsupport θ).indicator fun x => ((S (J n)).1 x).1
  set g : ℕ → ι → M → V := fun n i x => ((S (J n)).1 x).2 i
  have hfeq : ∀ n, f n =ᵐ[frameVolume e] fun x => ((S (J n)).1 x).1 := fun n => by
    filter_upwards [coeFn_jetSmul he hθ (J n)] with x hx
    by_cases h : x ∈ tsupport θ
    · simp only [f, indicator_of_mem h]
    · simp [f, indicator_of_notMem h, S, hx, image_eq_zero_of_notMem_tsupport h]
  have hle : ∀ {q : M → V} (n : ℕ),
      (∀ᵐ x ∂frameVolume e, ‖q x‖ ≤ ‖((S (J n)).1 : M → V × (ι → V)) x‖) →
      eLpNorm q 2 (frameVolume e) ≤ A := fun {q} n h => by
    refine (eLpNorm_mono_ae h).trans ?_
    rw [← Lp.enorm_def, ← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]
    show ‖S (J n)‖ ≤ _
    exact ((S.le_opNorm _).trans (mul_le_of_le_one_right (by positivity) (hJ1 n).le)).trans_eq rfl
  have hm : ∀ n, MemLp (fun x => ((S (J n)).1 x).1) 2 (frameVolume e) := fun n =>
    (ContinuousLinearMap.fst ℝ V (ι → V)).comp_memLp' (Lp.memLp _)
  obtain ⟨φ, F, hφ, hF, hlim⟩ :=
    SobolevEmbedding.exists_subseq_tendsto_eLpNorm_of_compact he hθc.isCompact (f := f) (g := g)
      (fun n => (hm n).ae_eq (hfeq n).symm)
      (fun n i => ((ContinuousLinearMap.proj i : (ι → V) →L[ℝ] V).comp
        (ContinuousLinearMap.snd ℝ V (ι → V))).comp_memLp' (Lp.memLp _))
      (fun n i => ((S (J n)).2 i).congr (hfeq n).symm (ae_eq_refl _))
      (fun n x hx => indicator_of_notMem hx _) (A := A + Fintype.card ι * A) fun n => by
        rw [ENNReal.coe_add, ENNReal.coe_mul]
        refine add_le_add (hle n ?_) ((Finset.sum_le_sum fun i _ => hle n ?_).trans (le_of_eq ?_))
        · filter_upwards [hfeq n] with x hx
          rw [hx]
          exact norm_fst_le _
        · exact ae_of_all _ fun x => (norm_le_pi_norm _ i).trans (norm_snd_le _)
        · simp
  refine ⟨φ, hF.toLp F, hφ, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine hlim.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [coeFn_jetValue he (S (J (φ n))), hF.coeFn_toLp, hfeq (φ n)] with x hx hx' hx''
  rw [Pi.sub_apply, Pi.sub_apply, hx, hx', hx'']

/-- **Rellich on a compact piece**: the value of a jet cut off by a function with compact support
depends compactly on the jet. -/
theorem isCompactOperator_jetValue_jetSmul {θ : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθc : HasCompactSupport θ) :
    IsCompactOperator (jetValue he V ∘L jetSmul he hθ) := by
  refine (isCompactOperator_iff_isCompact_closure_image_ball
    (jetValue he V ∘L jetSmul he hθ).toLinearMap (zero_lt_one (α := ℝ))).2
    (isCompact_iff_isSeqCompact.2 ?_)
  intro y hy
  have hnear : ∀ n : ℕ, ∃ J, ‖J‖ < 1 ∧
      dist (y n) (jetValue he V (jetSmul he hθ J)) < 1 / (n + 1) := fun n => by
    obtain ⟨w, ⟨J, hJ, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 (hy n) _ Nat.one_div_pos_of_nat
    exact ⟨J, mem_ball_zero_iff.1 hJ, hw⟩
  choose J hJ1 hJy using hnear
  obtain ⟨φ, G, hφ, hconv⟩ := exists_subseq_tendsto_jetValue hθ hθc hJ1
  refine ⟨G, mem_closure_of_tendsto hconv (Eventually.of_forall fun n => ?_), φ, hφ, ?_⟩
  · exact mem_image_of_mem _ (mem_ball_zero_iff.2 (hJ1 (φ n)))
  · refine (tendsto_iff_of_dist ?_).2 hconv
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hJy (φ n)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop

omit [SigmaCompactSpace M] in
/-- Complementary cut-offs of a jet add up to it. -/
theorem jetSmul_add_jetSmul {θ θ' : M → ℝ} (hθ : IsBoundedCutoff e θ)
    (hθ' : IsBoundedCutoff e θ') (h : ∀ x, θ x + θ' x = 1) (J : ↥(frameSobolevJets V he)) :
    jetSmul he hθ J + jetSmul he hθ' J = J := by
  refine Subtype.ext (Lp.ext ?_)
  rw [Submodule.coe_add]
  filter_upwards [coeFn_jetSmul he hθ J, coeFn_jetSmul he hθ' J,
    Lp.coeFn_add (jetSmul he hθ J).1 (jetSmul he hθ' J).1] with x h1 h2 h3
  rw [h3, Pi.add_apply, h1, h2]
  have hd : ∀ i, frameDeriv e i θ x + frameDeriv e i θ' x = 0 := fun i => by
    rw [← frameDeriv_fun_add e i (hθ.contMDiff.mdifferentiableAt (by simp))
      (hθ'.contMDiff.mdifferentiableAt (by simp)), funext h]
    exact frameDeriv_fun_const e i (1 : ℝ) x
  refine Prod.ext ?_ (funext fun i => ?_)
  · show θ x • (J.1 x).1 + θ' x • (J.1 x).1 = _
    rw [← add_smul, h, one_smul]
  · show θ x • (J.1 x).2 i + frameDeriv e i θ x • (J.1 x).1 +
      (θ' x • (J.1 x).2 i + frameDeriv e i θ' x • (J.1 x).1) = _
    rw [add_add_add_comm, ← add_smul, ← add_smul, h, hd, one_smul, zero_smul, add_zero]

omit [SigmaCompactSpace M] in
/-- A jet cut off by a function vanishing near the complement of a set vanishes outside it. -/
theorem jetSmul_mem_supportedJets {θ : M → ℝ} (hθ : IsBoundedCutoff e θ) {S : Set M}
    (h : ∀ x ∉ S, θ =ᶠ[𝓝 x] fun _ => 0) (J : ↥(frameSobolevJets V he)) :
    jetSmul he hθ J ∈ supportedJets V he S := by
  rw [mem_supportedJets]
  filter_upwards [coeFn_jetSmul he hθ J] with x hx hxS
  have hd : ∀ i, frameDeriv e i θ x = 0 := fun i => by
    unfold frameDeriv
    rw [(h x hxS).mfderiv_eq, mfderiv_const]
    rfl
  rw [hx]
  simp [(h x hxS).self_of_nhds, hd]
  rfl

end FurtherProofs.PropertyP
