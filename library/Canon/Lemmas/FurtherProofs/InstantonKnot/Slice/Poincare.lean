/-
The inequality of Poincaré for metric bundles.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Rellich
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Parallel

/-!
# The inequality of Poincaré

Let a bounded operator `B` on the sections of class `L²_1` control them outside a compact set, and
let no parallel section be in its kernel.  Then the covariant derivative and `B` control all
sections of class `L²_1`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_norm_le`: the inequality.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_eLpNorm_le`: closed manifolds.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_eLpNorm_le_add`: manifolds with ends.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsExhaustion stepCutoff)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {n : ℕ}
  {T : MetricFrame I M n} {θ : M → ℝ}

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The inequality of Poincaré.** -/
theorem exists_norm_le [CompleteSpace X] (F : MetricBundle T V) (hθ : IsBoundedCutoff T.frame θ)
    (hc : HasCompactSupport θ) (B : F.jets →L[ℝ] X)
    (hB : ∀ J, ‖F.jetValue J‖ ≤ ‖F.jetValue (F.jetSmul hθ J)‖ + ‖B J‖)
    (h0 : ∀ (J : F.jets) w, F.IsJet J.1 w → F.gradient w = 0 → B J = 0 → w = 0) :
    ∃ C : ℝ≥0, ∀ J, ‖F.jetValue J‖ ≤ C * (‖F.jetGradient J‖ + ‖B J‖) := by
  set D := F.jetGradient.prod B
  set K := F.jetValue ∘L F.jetSmul hθ
  have hle (J : F.jets) : ‖J‖ ≤ 2 * (‖D J‖ + ‖K J‖) := by
    have h1 : ‖J‖ ≤ ‖F.jetValue J‖ + ‖F.jetGradient J‖ := by
      refine abs_le_of_sq_le_sq' (?_ : ‖J.1‖ ^ 2 ≤ _) (by positivity) |>.2
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have h2 := norm_nonneg (F.jetValue J)
      have h3 := norm_nonneg (F.jetGradient J)
      show ‖F.jetValue J‖ ^ 2 + ‖F.jetGradient J‖ ^ 2 ≤ _
      nlinarith
    have h2 : ‖F.jetGradient J‖ ≤ ‖D J‖ := norm_fst_le (D J)
    have h3 : ‖B J‖ ≤ ‖D J‖ := norm_snd_le (D J)
    have h4 : ‖F.jetValue J‖ ≤ ‖K J‖ + ‖B J‖ := hB J
    linarith [norm_nonneg (K J)]
  have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 fun J hJ => by
    have h1 : F.jetGradient J = 0 := congrArg Prod.fst hJ
    have h2 := (isLocalJet_jet J).congr (ae_eq_refl _)
      (show _ =ᵐ[T.volume] 0 by rw [h1]; exact Lp.coeFn_zero _ _ _)
    obtain ⟨w, hw, hJw, hw0⟩ := h2.exists_parallel
    have h3 : F.IsJet J.1 w := ⟨hw, hJw, by
      rw [hw0]
      exact (show J.1.snd = 0 from h1) ▸ Lp.coeFn_zero _ _ _⟩
    refine F.injective_jetValue (Lp.ext (hJw.trans ?_))
    rw [h0 J w h3 hw0 (congrArg Prod.snd hJ), map_zero]
    exact (Lp.coeFn_zero _ _ _).symm
  obtain ⟨C, hC⟩ := D.antilipschitz_of_injective_of_isClosed_range hinj
    (FloerAnalysis.semiFredholm_of_norm_le D K (F.isCompactOperator_jetValue_jetSmul hθ hc) hle).2
  refine ⟨C, fun J => ?_⟩
  have h1 : ‖J‖ ≤ C * ‖D J‖ := by
    have h2 := hC.le_mul_norm_sub J 0
    simpa using h2
  have h2 : ‖F.jetValue J‖ ≤ ‖J‖ := WithLp.norm_fst_le _ J.1
  have h3 : ‖D J‖ ≤ ‖F.jetGradient J‖ + ‖B J‖ :=
    max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  exact h2.trans (h1.trans (mul_le_mul_of_nonneg_left h3 C.2))

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {w : M → V}

/-- **Sections of bundles over closed manifolds**: if no parallel section except zero has the image
zero under a parallel map, then the sections with image zero are bounded by their covariant
derivatives. -/
theorem exists_eLpNorm_le [CompactSpace M] {R : V →ₗ[ℝ] W} (hR : IsParallel F F' R)
    (h0 : ∀ w, F.IsSmooth w → (∀ x, R (w x) = 0) → F.gradient w = 0 → w = 0) :
    ∃ C : ℝ≥0, ∀ w, F.IsSmooth w → (∀ x, R (w x) = 0) →
      eLpNorm w 2 T.volume ≤ C * eLpNorm (F.gradient w) 2 T.volume := by
  have h1 := isBoundedCutoff_of_hasCompactSupport T (θ := fun _ => 1) contMDiff_const
    (HasCompactSupport.of_compactSpace _)
  set B := R.toContinuousLinearMap.compLpL 2 T.volume ∘L F.jetValue
  have hB (J : F.jets) : B J =ᵐ[T.volume] fun x => R (F.jetValue J x) :=
    R.toContinuousLinearMap.coeFn_compLp (F.jetValue J)
  obtain ⟨C, hC⟩ := F.exists_norm_le h1 (HasCompactSupport.of_compactSpace _) B (fun J => by
    rw [jetSmul_eq_self h1 (S := univ) (fun _ _ => Eventually.of_forall fun _ => rfl)
      (mem_supportedJets.2 (ae_of_all _ fun x hx => absurd (mem_univ x) hx))]
    exact le_add_of_nonneg_right (norm_nonneg _)) fun J w hw hw0 hJ => by
      refine h0 w hw.isSmooth (fun x => ?_) hw0
      have h2 : (fun x => ‖R (w x)‖) =ᵐ[T.volume] fun _ => (0 : ℝ) := by
        have h3 := (hB J).symm.trans (hJ ▸ Lp.coeFn_zero W 2 T.volume)
        filter_upwards [h3, hw.fst_ae_eq] with x h4 h5
        rw [← h5]
        exact (congrArg norm h4).trans norm_zero
      exact norm_eq_zero.1 (congrFun (((hR.isSmooth hw.isSmooth).continuous_norm.ae_eq_iff_eq
        T.volume continuous_const).1 h2) x)
  refine ⟨C, fun w hw hRw => ?_⟩
  obtain ⟨J, hJ⟩ := hw.exists_isJet (HasCompactSupport.of_compactSpace w)
  have h2 : B J = 0 := by
    refine Lp.ext ((hB J).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero W 2 T.volume).symm))
    filter_upwards [hJ.fst_ae_eq] with x hx
    exact (congrArg R hx).trans (hRw x)
  have h3 := hC J
  rw [h2, norm_zero, add_zero] at h3
  rw [← eLpNorm_congr_ae hJ.fst_ae_eq, ← eLpNorm_congr_ae hJ.snd_ae_eq, ← Lp.enorm_def,
    ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h3

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The length of a parallel section is locally constant. -/
theorem IsSmooth.isClopen_norm_sq_eq (hw : F.IsSmooth w) (h : F.gradient w = 0) (c : ℝ) :
    IsClopen {x | ‖w x‖ ^ 2 = c} := by
  have h1 : ContMDiff I 𝓘(ℝ) ∞ fun x => ‖w x‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using hw.contMDiff_inner hw
  have h2 (x : M) (j : Fin n) : frameDeriv T.frame j (fun x => ‖w x‖ ^ 2) x = 0 := by
    have h3 := frameDeriv_inner (i := j) (hw.isDiffAt x) (hw.isDiffAt x)
    rw [show F.deriv j w x = 0 from congrArg (fun a : PiLp 2 fun _ : Fin n => V => a j)
      (congrFun h x), inner_zero_left, inner_zero_right, add_zero] at h3
    simpa only [real_inner_self_eq_norm_sq] using h3
  have h3 (x : M) : mfderiv I 𝓘(ℝ) (fun x => ‖w x‖ ^ 2) x = 0 := by
    refine ContinuousLinearMap.coe_injective
      (((T.isLocalFrameOn _).toBasisAt (T.mem_source_index x)).ext fun i => ?_)
    rw [IsLocalFrameOn.toBasisAt_coe, ContinuousLinearMap.coe_coe, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    exact (congrArg (T.turn (T.index x) x i j * ·) (h2 x j)).trans (mul_zero _)
  exact ((IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    eventually_eq_of_mfderiv_eq_zero isOpen_univ (fun z _ => h1.mdifferentiable (by simp) z)
      (fun z _ => h3 z) (mem_univ x)).isClopen_fiber c

/-- **Sections of bundles over manifolds with ends** are bounded by their covariant derivatives and
by their values far out, if all components have points far out. -/
theorem exists_eLpNorm_le_add (F : MetricBundle T V) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ)
    {t : ℝ} (ht : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, t + 1 < τ x) :
    ∃ C : ℝ≥0, ∀ w, F.IsSmooth w → HasCompactSupport w → eLpNorm w 2 T.volume ≤
      C * (eLpNorm (F.gradient w) 2 T.volume + eLpNorm w 2 (T.volume.restrict {x | t < τ x})) := by
  have hθ := hτ.isBoundedCutoff_step t
  have hθ' := hτ.isBoundedCutoff_one_sub_step t
  have hθc : HasCompactSupport fun x => stepCutoff t (τ x) :=
    hτ.hasCompactSupport_comp fun _ h => PropertyP.stepCutoff_eq_zero h
  set B := F.jetValue ∘L F.jetSmul hθ'
  have hB (J : F.jets) : B J =ᵐ[T.volume] fun x => (1 - stepCutoff t (τ x)) • F.jetValue J x :=
    coeFn_jetValue_jetSmul hθ' J
  obtain ⟨C, hC⟩ := F.exists_norm_le hθ hθc B (fun J => by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1
    refine Lp.ext ?_
    filter_upwards [coeFn_jetValue_jetSmul hθ J, hB J,
      Lp.coeFn_add (F.jetValue (F.jetSmul hθ J)) (B J)] with x h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2, ← add_smul, add_sub_cancel, one_smul]) fun J w hw hw0 hJ => by
      have hO : IsOpen {x | t + 1 < τ x} := isOpen_lt continuous_const hτ.contMDiff.continuous
      have h1 : EqOn (fun x => ‖w x‖) (fun _ => 0) {x | t + 1 < τ x} := by
        refine Measure.eqOn_open_of_ae_eq (μ := T.volume) ?_ hO
          hw.isSmooth.continuous_norm.continuousOn continuousOn_const
        refine (ae_restrict_iff' hO.measurableSet).2 ?_
        filter_upwards [(hB J).symm.trans (hJ ▸ Lp.coeFn_zero V 2 T.volume), hw.fst_ae_eq]
          with x h2 h3 h4
        rw [PropertyP.stepCutoff_eq_zero (le_of_lt h4), sub_zero, one_smul] at h2
        exact (congrArg norm (h3.symm.trans h2)).trans norm_zero
      funext y
      obtain ⟨x, hx, hxt⟩ := ht _ (hw.isSmooth.isClopen_norm_sq_eq hw0 (‖w y‖ ^ 2)) ⟨y, rfl⟩
      have h2 : ‖w x‖ ^ 2 = ‖w y‖ ^ 2 := hx
      rw [show ‖w x‖ = 0 from h1 hxt, eq_comm] at h2
      simpa using h2
  refine ⟨C, fun w hw hwc => ?_⟩
  obtain ⟨J, hJ⟩ := hw.exists_isJet hwc
  have h1 := hC J
  have h2 : ‖B J‖ₑ ≤ eLpNorm w 2 (T.volume.restrict {x | t < τ x}) := by
    rw [Lp.enorm_def, ← eLpNorm_indicator_eq_eLpNorm_restrict
      (isOpen_lt continuous_const hτ.contMDiff.continuous).measurableSet]
    refine eLpNorm_mono_ae ?_
    filter_upwards [hB J, hJ.fst_ae_eq] with x h3 h4
    rw [h3, show F.jetValue J x = w x from h4]
    by_cases hx : t < τ x
    · rw [indicator_of_mem (show x ∈ {x | t < τ x} from hx), norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (sub_nonneg.2 (PropertyP.stepCutoff_le_one t _))]
      linarith [PropertyP.stepCutoff_nonneg t (τ x)]
    · simp [PropertyP.stepCutoff_eq_one (not_lt.1 hx)]
  rw [← eLpNorm_congr_ae hJ.fst_ae_eq, ← eLpNorm_congr_ae hJ.snd_ae_eq]
  refine le_trans ?_ (mul_le_mul' le_rfl (add_le_add le_rfl h2))
  rw [← Lp.enorm_def, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal h1

end MetricBundle

end FurtherProofs.InstantonKnot
