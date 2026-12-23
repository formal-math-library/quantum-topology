/-
The inequality of Poincaré for functions on a manifold which are controlled far out.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Smooth

/-!
# The inequality of Poincaré

On a manifold without compact components with an exhaustion `τ`, a function with compact support is
bounded in `L²` by its derivatives and by its values far out.

## Main results

* `FurtherProofs.PropertyP.isClopen_of_frameDeriv_eq_zero`: functions without derivatives are
  locally constant.
* `FurtherProofs.PropertyP.IsExhaustion.exists_eLpNorm_le`: the inequality.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

/-- A smooth function whose derivatives along a frame vanish is locally constant. -/
theorem isClopen_of_frameDeriv_eq_zero (he : IsLocalFrameOn I E ∞ e univ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {v : M → V} (hv : ContMDiff I 𝓘(ℝ, V) ∞ v)
    (h : ∀ i x, frameDeriv e i v x = 0) (c : V) : IsClopen {x | v x = c} :=
  ((IsLocallyConstant.iff_eventually_eq v).2 fun _ => eventually_eq_of_mfderiv_eq_zero isOpen_univ
    (fun z _ => hv.mdifferentiable (by simp) z) (fun z _ => ContinuousLinearMap.coe_injective
      ((he.toBasisAt (mem_univ z)).ext fun i => by
        rw [he.toBasisAt_coe]
        exact h i z)) (mem_univ _)).isClopen_fiber c

omit [TopologicalSpace M] in
/-- The norm of a pair of functions is at most the sum of the norms. -/
theorem norm_le_fst_add_snd {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace M] {μ : Measure M}
    (f : Lp (V × W) 2 μ) : ‖f‖ ≤ ‖(ContinuousLinearMap.fst ℝ V W).compLp f‖ +
      ‖(ContinuousLinearMap.snd ℝ V W).compLp f‖ := by
  set a := (ContinuousLinearMap.fst ℝ V W).compLp f
  set b := (ContinuousLinearMap.snd ℝ V W).compLp f
  set i := ContinuousLinearMap.inl ℝ V W
  set j := ContinuousLinearMap.inr ℝ V W
  have h : f = i.compLp a + j.compLp b := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (i.compLp a) (j.compLp b), i.coeFn_compLp a, j.coeFn_compLp b,
      (ContinuousLinearMap.fst ℝ V W).coeFn_compLp f,
      (ContinuousLinearMap.snd ℝ V W).coeFn_compLp f] with x h1 h2 h3 h4 h5
    rw [h1, Pi.add_apply, h2, h3, h4, h5]
    simp [i, j]
  calc ‖f‖ = ‖i.compLp a + j.compLp b‖ := congrArg norm h
    _ ≤ ‖i.compLp a‖ + ‖j.compLp b‖ := norm_add_le _ _
    _ ≤ ‖a‖ + ‖b‖ := add_le_add
      ((i.norm_compLp_le a).trans (mul_le_of_le_one_left (norm_nonneg _)
        (ContinuousLinearMap.norm_inl_le_one ℝ V W)))
      ((j.norm_compLp_le b).trans (mul_le_of_le_one_left (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one ℝ V W)))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype ι]
  {τ : M → ℝ}

/-- **The inequality of Poincaré** for functions which are controlled far out, where all components
have points. -/
theorem IsExhaustion.exists_eLpNorm_le (hτ : IsExhaustion e τ) (he : IsLocalFrameOn I E ∞ e univ)
    {t : ℝ} (ht : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, t + 1 < τ x) :
    ∃ C : ℝ≥0, ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f →
      eLpNorm f 2 (frameVolume e) ≤ C * (eLpNorm (fun x i => frameDeriv e i f x) 2 (frameVolume e) +
        eLpNorm f 2 ((frameVolume e).restrict {x | t < τ x})) := by
  have := isOpenPosMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume he
  have := completeSpace_frameSobolevJets (V := ℝ) he
  set μ := frameVolume e
  have hθ := hτ.isBoundedCutoff_step t
  have hθ' := hτ.isBoundedCutoff_one_sub_step t
  have hθc : HasCompactSupport fun x => stepCutoff t (τ x) :=
    hτ.hasCompactSupport_comp fun _ h => stepCutoff_eq_zero h
  -- the derivatives and the value far out
  set D : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp (ι → ℝ) 2 μ × Lp ℝ 2 μ :=
    ((ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).compLpL 2 μ ∘L (frameSobolevJets ℝ he).subtypeL).prod
      (jetValue he ℝ ∘L jetSmul he hθ')
  set K := jetValue he ℝ ∘L jetSmul he hθ
  have hDJ : ∀ J, (D J).1 =ᵐ[μ] fun x => (J.1 x).2 := fun J =>
    (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).coeFn_compLp J.1
  have hDJ' : ∀ J, (D J).2 =ᵐ[μ] fun x => (1 - stepCutoff t (τ x)) * (J.1 x).1 := fun J => by
    filter_upwards [coeFn_jetValue he (jetSmul he hθ' J), coeFn_jetSmul he hθ' J] with x h1 h2
    exact h1.trans (congrArg Prod.fst h2)
  have hadd : ∀ J, jetValue he ℝ J = K J + (D J).2 := fun J =>
    (congrArg (jetValue he ℝ)
      (jetSmul_add_jetSmul hθ hθ' (fun x => add_sub_cancel _ _) J)).symm.trans (map_add _ _ _)
  have hle : ∀ J, ‖J‖ ≤ 2 * (‖D J‖ + ‖K J‖) := fun J => by
    have h1 : ‖J‖ ≤ ‖jetValue he ℝ J‖ + ‖(D J).1‖ := norm_le_fst_add_snd J.1
    rw [hadd] at h1
    linarith [norm_add_le (K J) (D J).2, norm_fst_le (D J), norm_snd_le (D J), norm_nonneg (K J)]
  have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 fun J hJ => by
    have h1 : (fun x => (J.1 x).2) =ᵐ[μ] 0 := by
      refine (hDJ J).symm.trans ?_
      rw [hJ]
      exact Lp.coeFn_zero _ _ _
    have h2 : (fun x => (1 - stepCutoff t (τ x)) * (J.1 x).1) =ᵐ[μ] 0 := by
      refine (hDJ' J).symm.trans ?_
      rw [hJ]
      exact Lp.coeFn_zero _ _ _
    obtain ⟨v, hv, hfv, hd⟩ := IsLocalJet.exists_contMDiff (he := he) (L := fun _ _ => 0)
      (f := fun x => (J.1 x).1) (fun _ => contMDiff_const)
      ⟨fun L _ => ((ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp_memLp' (Lp.memLp J.1)).restrict L,
        fun i L _ => MemLp.zero, fun i => (J.2 i).congr (ae_eq_refl _) (h1.mono fun x hx =>
          congrFun hx i)⟩
    have hdense : Dense {x | t + 1 < τ x → v x = 0} := μ.dense_of_ae (by
      filter_upwards [h2, hfv] with x h3 h4 h5
      simpa [stepCutoff_eq_zero h5.le, h4] using h3)
    refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he J (hfv.trans (ae_of_all _ fun y => ?_))
    have hU := isClopen_of_frameDeriv_eq_zero he hv hd (v y)
    obtain ⟨x, ⟨hxy, hx⟩, hx'⟩ := hdense.inter_open_nonempty ({x | v x = v y} ∩ {x | t + 1 < τ x})
      (hU.isOpen.inter (isOpen_lt continuous_const hτ.contMDiff.continuous)) (ht _ hU ⟨y, rfl⟩)
    exact hxy.symm.trans (hx' hx)
  obtain ⟨C, hC⟩ := D.antilipschitz_of_injective_of_isClosed_range hinj
    (FloerAnalysis.semiFredholm_of_norm_le D K (isCompactOperator_jetValue_jetSmul hθ hθc) hle).2
  refine ⟨C, fun f hf hfc => ?_⟩
  obtain ⟨J, hJ⟩ := exists_jet_of_hasCompactSupport he hf hfc
  have h1 : eLpNorm f 2 μ ≤ ‖J‖ₑ := by
    refine (eLpNorm_mono_ae ?_).trans_eq (Lp.enorm_def J.1).symm
    filter_upwards [hJ] with x hx
    rw [hx]
    exact norm_fst_le (f x, fun i => frameDeriv e i f x)
  have h2 : ‖J‖ₑ ≤ C * ‖D J‖ₑ := by simpa using hC J 0
  have h3 : ‖(D J).1‖ₑ = eLpNorm (fun x i => frameDeriv e i f x) 2 μ := by
    rw [Lp.enorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hDJ J, hJ] with x h3 h4
    rw [h3, h4]
  have h4 : ‖(D J).2‖ₑ ≤ eLpNorm f 2 (μ.restrict {x | t < τ x}) := by
    rw [Lp.enorm_def, ← eLpNorm_indicator_eq_eLpNorm_restrict
      (isOpen_lt continuous_const hτ.contMDiff.continuous).measurableSet]
    refine eLpNorm_mono_ae ?_
    filter_upwards [hDJ' J, hJ] with x h4 h5
    rw [h4, h5]
    by_cases hx : t < τ x
    · rw [indicator_of_mem (show x ∈ {x | t < τ x} from hx), norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (sub_nonneg.2 (stepCutoff_le_one t _))]
      linarith [stepCutoff_nonneg t (τ x)]
    · simp [stepCutoff_eq_one (not_lt.1 hx)]
  refine h1.trans (h2.trans (mul_le_mul' le_rfl (le_trans ?_ (add_le_add h3.le h4))))
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
    (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))

end FurtherProofs.PropertyP
