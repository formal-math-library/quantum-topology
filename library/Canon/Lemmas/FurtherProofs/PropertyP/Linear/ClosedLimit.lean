/-
Limits of approximate solutions of elliptic systems on closed manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.LocalRegularity
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Jets
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac

/-!
# Limits of approximate solutions on closed manifolds

On a closed framed manifold let smooth functions of norm one in `L²` be given on which an operator
of Dirac type tends to zero in `L²`.  A subsequence converges almost everywhere, with all its first
derivatives, to a smooth function which is a solution and not zero.

## Main result

* `FurtherProofs.PropertyP.IsDiracSymbol.exists_subseq_tendsto`
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W}

/-- **Limits of approximate solutions** of a system of Dirac type on a closed manifold. -/
theorem IsDiracSymbol.exists_subseq_tendsto (hγ : IsDiracSymbol γ)
    (he : IsLocalFrameOn I E ∞ e univ) {B : M → V →L[ℝ] W} (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ B)
    {w : ℕ → M → V} (hw : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (w n))
    (h1 : ∀ n, eLpNorm (w n) 2 (frameVolume e) = 1)
    (h0 : Tendsto (fun n => eLpNorm (fun x => ∑ i, γ i (frameDeriv e i (w n) x) + B x (w n x)) 2
      (frameVolume e)) atTop (𝓝 0)) :
    ∃ (v : M → V) (φ : ℕ → ℕ), ContMDiff I 𝓘(ℝ, V) ∞ v ∧ StrictMono φ ∧ v ≠ 0 ∧
      (∀ x, ∑ i, γ i (frameDeriv e i v x) + B x (v x) = 0) ∧
      ∀ᵐ x ∂frameVolume e, Tendsto (fun n => w (φ n) x) atTop (𝓝 (v x)) ∧
        ∀ i, Tendsto (fun n => frameDeriv e i (w (φ n)) x) atTop (𝓝 (frameDeriv e i v x)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  set μ := frameVolume e
  -- bounds on the closed manifold
  have hB' : MemLp B ∞ μ := by
    obtain ⟨C, hC⟩ := (HasCompactSupport.of_compactSpace B).exists_bound_of_continuous hB.continuous
    exact memLp_top_of_bound hB.continuous.aestronglyMeasurable C (ae_of_all _ hC)
  obtain ⟨N, hN⟩ : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N := by
    set F : M → ι → ι → ι → ℝ := fun x i j k => structureFunction he i j k x
    have hF : Continuous F := continuous_pi fun i => continuous_pi fun j => continuous_pi fun k =>
      (contMDiff_structureFunction he i j k).continuous
    obtain ⟨N, hN⟩ := (HasCompactSupport.of_compactSpace F).exists_bound_of_continuous hF
    exact ⟨N, fun x i j k => ((norm_le_pi_norm (F x i j) k).trans ((norm_le_pi_norm (F x i) j).trans
      (norm_le_pi_norm (F x) i))).trans (hN x)⟩
  have hτ : IsExhaustion e fun _ : M => (0 : ℝ) :=
    ⟨contMDiff_const, fun R => (isClosed_le continuous_const continuous_const).isCompact, 0,
      fun x i => by rw [frameDeriv_fun_const, abs_zero]⟩
  have hθ : IsBoundedCutoff e fun _ : M => (1 : ℝ) :=
    ⟨contMDiff_const, 1, fun x => ⟨by simp, fun i => by
      rw [frameDeriv_fun_const, abs_zero]; exact zero_le_one⟩⟩
  -- the jets
  choose J hJ using fun n => exists_jet_of_hasCompactSupport he (hw n)
    (HasCompactSupport.of_compactSpace (w n))
  set T := diracOperator he γ (fieldMulL μ B hB')
  have hT : ∀ K : ↥(frameSobolevJets V he), T K =ᵐ[μ] fun x =>
      ∑ i, γ i ((K.1 x).2 i) + B x (K.1 x).1 := fun K => by
    rw [show T K = _ from diracOperator_eq_add K]
    filter_upwards [Lp.coeFn_add (diracOperator he γ 0 K) (fieldMulL μ B hB' (jetValue he V K)),
      coeFn_diracOperator_zero (γ := γ) K, coeFn_fieldMulL hB' (jetValue he V K),
      coeFn_jetValue he K] with x h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, h4]
  have hTJ : Tendsto (fun n => T (J n)) atTop (𝓝 0) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine h0.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hT (J n), hJ n, Lp.coeFn_zero W 2 μ] with x h1 h2 h3
    rw [Pi.sub_apply, h1, h2, h3, Pi.zero_apply, sub_zero]
  have hv : ∀ n, jetValue he V (J n) =ᵐ[μ] w n := fun n => by
    filter_upwards [coeFn_jetValue he (J n), hJ n] with x h1 h2
    rw [h1, h2]
  have hv1 : ∀ n, ‖jetValue he V (J n)‖ = 1 := fun n => by
    rw [Lp.norm_def, eLpNorm_congr_ae (hv n), h1, ENNReal.toReal_one]
  -- the map to the image and the value is a closed embedding
  set S : ↥(frameSobolevJets V he) →L[ℝ] Lp W 2 μ × Lp V 2 μ := T.prod (jetValue he V)
  set C := diracConstant γ N * (1 + ‖fieldMulL μ B hB'‖) * 2
  have hC : 0 ≤ C := by have := diracConstant_pos γ N; positivity
  have hS : ∀ K, ‖K‖ ≤ C * ‖S K‖ := fun K => by
    have h2 := norm_le_diracOperator hτ hγ hN (fieldMulL μ B hB') K
    have h3 : ‖T K‖ ≤ ‖S K‖ := norm_fst_le (S K)
    have h4 : ‖jetValue he V K‖ ≤ ‖S K‖ := norm_snd_le (S K)
    refine h2.trans ?_
    rw [mul_assoc _ 2]
    have := diracConstant_pos γ N
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have := completeSpace_frameSobolevJets (V := V) he
  have hSe : Topology.IsClosedEmbedding S :=
    (AddMonoidHomClass.antilipschitz_of_bound S (K := ⟨C, hC⟩) hS).isClosedEmbedding
      S.uniformContinuous
  -- a subsequence
  have hb : Bornology.IsBounded (range J) := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto _ hTJ).exists_norm_le
    refine (isBounded_iff_forall_norm_le.2 ⟨C * max R 1, ?_⟩)
    rintro _ ⟨n, rfl⟩
    refine (hS (J n)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact norm_prod_le_iff.2 ⟨(hR _ (mem_range_self n)).trans (le_max_left _ _),
      (hv1 n).le.trans (le_max_right _ _)⟩
  obtain ⟨K, hK, hJK⟩ := (isCompactOperator_jetValue_jetSmul (he := he) (V := V) hθ
    (HasCompactSupport.of_compactSpace _)).image_subset_compact_of_bounded
      (f := (jetValue he V ∘L jetSmul he hθ).toLinearMap) hb
  have hJ1 : ∀ n, jetSmul he hθ (J n) = J n := fun n => by
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [coeFn_jetSmul he hθ (J n)] with x hx
    rw [hx]
    simp only [one_smul, frameDeriv_fun_const, zero_smul, add_zero]
  obtain ⟨G, -, φ, hφ, hG⟩ := hK.tendsto_subseq (x := fun n => jetValue he V (J n)) fun n => by
    refine hJK ⟨J n, mem_range_self n, ?_⟩
    show jetValue he V (jetSmul he hθ (J n)) = _
    rw [hJ1]
  obtain ⟨K₀, hK₀, hJ₀⟩ : ∃ K₀, S K₀ = (0, G) ∧ Tendsto (fun n => J (φ n)) atTop (𝓝 K₀) := by
    have h2 : Tendsto (fun n => S (J (φ n))) atTop (𝓝 (0, G)) :=
      (hTJ.comp hφ.tendsto_atTop).prodMk_nhds hG
    obtain ⟨K₀, hK₀⟩ := hSe.isClosed_range.mem_of_tendsto h2
      (Eventually.of_forall fun n => mem_range_self _)
    exact ⟨K₀, hK₀, hSe.isInducing.tendsto_nhds_iff.2 (hK₀ ▸ h2)⟩
  -- the limit is smooth
  have hT₀ : T K₀ = 0 := congrArg Prod.fst hK₀
  obtain ⟨v, hvs, hvK⟩ := hγ.exists_contMDiffOn_of_jet isOpen_univ hB.contMDiffOn (J := K₀) (by
    filter_upwards [hT K₀, Lp.coeFn_zero W 2 μ] with x h1 h2 _
    rw [← h1, hT₀, h2, Pi.zero_apply])
  rw [contMDiffOn_univ] at hvs
  simp only [mem_univ, forall_const] at hvK
  obtain ⟨ψ, hψ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun n => (Lp.memLp (J (φ n)).1).1) (Lp.memLp K₀.1).1
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 (tendsto_subtype_rng.1 hJ₀))).exists_seq_tendsto_ae
  have hd : ∀ i, Continuous (frameDeriv e i v) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hvs (by simp)
  refine ⟨v, φ ∘ ψ, hvs, hφ.comp hψ, fun h => ?_, congrFun ((Continuous.ae_eq_iff_eq μ
    ((continuous_finsetSum _ fun i _ => (γ i).continuous.comp (hd i)).add
      (hB.continuous.clm_apply hvs.continuous)) continuous_const).1 ?_), ?_⟩
  · have h2 : jetValue he V K₀ = G := congrArg Prod.snd hK₀
    have h3 : ‖G‖ = 1 :=
      tendsto_nhds_unique hG.norm (tendsto_const_nhds.congr fun n => (hv1 _).symm)
    refine one_ne_zero (h3.symm.trans (norm_eq_zero.2 (h2.symm.trans (Lp.ext ?_))))
    filter_upwards [coeFn_jetValue he K₀, hvK, Lp.coeFn_zero V 2 μ] with x h4 h5 h6
    rw [h4, h5, h6, h]
  · filter_upwards [hT K₀, hvK, Lp.coeFn_zero W 2 μ] with x h2 h3 h4
    rw [hT₀, h4, h3] at h2
    exact h2.symm
  · filter_upwards [hae, hvK, ae_all_iff.2 hJ] with x h1 h2 h3
    simp only [h2, h3] at h1
    exact ⟨(continuous_fst.tendsto _).comp h1, fun i =>
      (((continuous_apply i).comp continuous_snd).tendsto _).comp h1⟩

end FurtherProofs.PropertyP
