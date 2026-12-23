/-
The formal adjoint of an operator of Dirac type, and weak solutions on complete framed manifolds.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.FrameDiracType.Regularity
import Canon.Lemmas.Manifold.SobolevEmbedding.Local
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracOperator
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The formal adjoint of an operator of Dirac type

Let `T u = ∑ i, γ i (e i u) + B u` be an operator of Dirac type on a framed manifold with a proper
function with bounded derivatives and bounded structure functions.  Integration by parts gives a
second operator of Dirac type, the formal adjoint, and it is the adjoint: every square integrable
weak solution is of class `L²_1` and a solution.  The part `B` of order zero may be any bounded
operator.

## Main definition

* `FurtherProofs.PropertyP.formalAdjoint`: the formal adjoint.

## Main results

* `FurtherProofs.PropertyP.inner_diracOperator`: Green's identity.
* `FurtherProofs.PropertyP.exists_jet_of_weakSolution`: weak solutions are solutions.
* `FurtherProofs.PropertyP.isAdjointPair_diracOperator`: the two statements together.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {θ : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W} {B : Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e)} {N : ℝ}

/-- Integration by parts of a smooth function with compact support against one of class `L²_1`. -/
theorem integral_bilin_eq_zero (b : V →L[ℝ] W →L[ℝ] ℝ) {w : M → V}
    (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) (hwc : HasCompactSupport w)
    (K : ↥(frameSobolevJets W he)) (i : ι) :
    Integrable (fun x => b (frameDeriv e i w x) (K.1 x).1 + b (w x) ((K.1 x).2 i) +
        frameDivergence he i x * b (w x) (K.1 x).1) (frameVolume e) ∧
      ∫ x, (b (frameDeriv e i w x) (K.1 x).1 + b (w x) ((K.1 x).2 i) +
        frameDivergence he i x * b (w x) (K.1 x).1) ∂frameVolume e = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have hf : LocallyIntegrable (fun x => (K.1 x).1) (frameVolume e) :=
    ((ContinuousLinearMap.fst ℝ W (ι → W)).comp_memLp' (Lp.memLp K.1)).locallyIntegrable
      one_le_two
  obtain ⟨φ, hφ, hφc, hφw⟩ := exists_testCutoff e hwc.isCompact
  obtain ⟨h1, h2, h3⟩ := (K.2 i).bilin_left b hw hf φ hφ hφc
  have e1 : (fun x => φ x • (b (w x) ((K.1 x).2 i) + b (frameDeriv e i w x) (K.1 x).1)) =
      fun x => b (frameDeriv e i w x) (K.1 x).1 + b (w x) ((K.1 x).2 i) := funext fun x => by
    by_cases hx : x ∈ tsupport w
    · rw [(hφw x hx).1, one_smul, add_comm]
    · simp [image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e i hx]
  have e2 : (fun x => (frameDeriv e i φ x + frameDivergence he i x * φ x) • b (w x) (K.1 x).1) =
      fun x => frameDivergence he i x * b (w x) (K.1 x).1 := funext fun x => by
    by_cases hx : x ∈ tsupport w
    · simp [(hφw x hx).1, (hφw x hx).2]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [e1] at h1 h3
  rw [e2] at h2 h3
  exact ⟨h1.add h2, by rw [integral_add h1 h2, h3, neg_add_cancel]⟩

/-- A square integrable function orthogonal to all jets vanishes. -/
theorem eq_zero_of_forall_inner_jetValue (he : IsLocalFrameOn I E ∞ e univ)
    {d : Lp V 2 (frameVolume e)} (horth : ∀ J, ⟪d, jetValue he V J⟫ = 0) : d = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  refine Lp.ext ?_
  have hd0 : ∀ w : V, ∀ᵐ x ∂frameVolume e, ⟪d x, w⟫ = 0 := fun w => by
    have hm : LocallyIntegrable (fun x => ⟪d x, w⟫) (frameVolume e) := fun x => by
      obtain ⟨s, hs, hsi⟩ := (Lp.memLp d).locallyIntegrable one_le_two x
      exact ⟨s, hs, Integrable.inner_const hsi w⟩
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hm fun g hg hgc => ?_
    obtain ⟨J, hJ⟩ := exists_jet_of_hasCompactSupport he
      (F := fun x => g x • w) (hg.smul contMDiff_const) hgc.smul_right
    rw [← horth J, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_jetValue he J, hJ] with x hx hJx
    rw [hx, hJx, real_inner_smul_right, smul_eq_mul]
  set bs := stdOrthonormalBasis ℝ V
  have hall : ∀ᵐ x ∂frameVolume e, ∀ i, ⟪d x, bs i⟫ = 0 := ae_all_iff.2 fun i => hd0 (bs i)
  filter_upwards [hall, Lp.coeFn_zero V 2 (frameVolume e)] with x hx h0
  rw [h0]
  simp only [Pi.zero_apply]
  rw [← bs.sum_repr' (d x)]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_comm, hx i, zero_smul]

/-- A jet is determined by its value. -/
theorem injective_jetValue (he : IsLocalFrameOn I E ∞ e univ) :
    Function.Injective (jetValue he V) := by
  refine (injective_iff_map_eq_zero _).2 fun J hJ =>
    frameSobolevJets_eq_zero_of_fst_ae_eq_zero he J ?_
  have h := coeFn_jetValue he J
  rw [hJ] at h
  filter_upwards [h, Lp.coeFn_zero V 2 (frameVolume e)] with x hx hx0
  rw [← hx, hx0]
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
/-- The divergences of the fields, contracted with the adjoint of the symbol, form a bounded
field. -/
theorem memLp_top_divergence (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (γ : ι → V →L[ℝ] W) :
    MemLp (fun x => ∑ i, frameDivergence he i x • ContinuousLinearMap.adjoint (γ i)) ∞
      (frameVolume e) := by
  refine memLp_top_of_bound (continuous_finsetSum _ fun i _ =>
    (continuous_frameDivergence he i).smul continuous_const).aestronglyMeasurable
    (∑ i, Fintype.card ι * N * ‖ContinuousLinearMap.adjoint (γ i)‖) (ae_of_all _ fun x => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ => hN x j i j).trans_eq ?_)) (norm_nonneg _)
  simp

/-- **The formal adjoint** of the operator with symbol `γ` and part `B` of order zero. -/
def formalAdjoint (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (γ : ι → V →L[ℝ] W)
    (B : Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e)) :
    ↥(frameSobolevJets W he) →L[ℝ] Lp V 2 (frameVolume e) :=
  diracOperator he (fun i => -ContinuousLinearMap.adjoint (γ i))
    (ContinuousLinearMap.adjoint B - fieldMulL (frameVolume e) _ (memLp_top_divergence hN γ))

omit [T2Space M] [SigmaCompactSpace M] in
/-- The values of the formal adjoint. -/
theorem coeFn_formalAdjoint (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (K : ↥(frameSobolevJets W he)) :
    formalAdjoint hN γ B K =ᵐ[frameVolume e] fun x =>
      ContinuousLinearMap.adjoint B (jetValue he W K) x -
        ∑ i, ContinuousLinearMap.adjoint (γ i)
          ((K.1 x).2 i + frameDivergence he i x • (K.1 x).1) := by
  rw [formalAdjoint, diracOperator_eq_add]
  set D := fieldMulL (frameVolume e) _ (memLp_top_divergence hN γ)
  filter_upwards [coeFn_diracOperator_zero (γ := fun i => -ContinuousLinearMap.adjoint (γ i)) K,
    Lp.coeFn_add (diracOperator he (fun i => -ContinuousLinearMap.adjoint (γ i)) 0 K)
      ((ContinuousLinearMap.adjoint B - D) (jetValue he W K)),
    Lp.coeFn_sub (ContinuousLinearMap.adjoint B (jetValue he W K)) (D (jetValue he W K)),
    coeFn_fieldMulL (memLp_top_divergence hN γ) (jetValue he W K), coeFn_jetValue he K]
    with x h1 h2 h3 h4 h5
  rw [h2, Pi.add_apply, h1, _root_.sub_apply, h3, Pi.sub_apply, h4, h5]
  simp only [map_add, map_smul, Finset.sum_add_distrib, _root_.neg_apply, Finset.sum_neg_distrib,
    FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply]
  abel

/-- **Green's identity.** -/
theorem inner_diracOperator {τ : M → ℝ} (hτ : IsExhaustion e τ)
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (J : ↥(frameSobolevJets V he))
    (K : ↥(frameSobolevJets W he)) :
    ⟪diracOperator he γ B J, jetValue he W K⟫ = ⟪jetValue he V J, formalAdjoint hN γ B K⟫ := by
  refine hτ.induction_on_smooth (P := fun J => ⟪diracOperator he γ B J, jetValue he W K⟫ =
      ⟪jetValue he V J, formalAdjoint hN γ B K⟫)
    (isClosed_eq ((diracOperator he γ B).continuous.inner continuous_const)
      ((jetValue he V).continuous.inner continuous_const)) (fun J w hw hwc hJw => ?_) J
  have hdiv := fun i => integral_bilin_eq_zero ((innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ) ∘L γ i) hw hwc K i
  have hadj : ⟪B (jetValue he V J), jetValue he W K⟫ =
      ⟪jetValue he V J, ContinuousLinearMap.adjoint B (jetValue he W K)⟫ :=
    (ContinuousLinearMap.adjoint_inner_right B _ _).symm
  rw [diracOperator_eq_add, inner_add_left, hadj, ← eq_sub_iff_add_eq, ← inner_sub_right,
    ← sub_eq_zero, L2.inner_def, L2.inner_def,
    ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  rw [show (0 : ℝ) = ∫ x, ∑ i, (((innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ) ∘L γ i) (frameDeriv e i w x)
      (K.1 x).1 + ((innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ) ∘L γ i) (w x) ((K.1 x).2 i) +
      frameDivergence he i x * ((innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ) ∘L γ i) (w x) (K.1 x).1)
      ∂frameVolume e by
    rw [integral_finsetSum _ fun i _ => (hdiv i).1]
    exact (Finset.sum_eq_zero fun i _ => (hdiv i).2).symm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_diracOperator_zero (γ := γ) J, coeFn_formalAdjoint (γ := γ) (B := B) hN K,
    coeFn_jetValue he J, coeFn_jetValue he K, hJw,
    Lp.coeFn_sub (formalAdjoint hN γ B K) (ContinuousLinearMap.adjoint B (jetValue he W K))]
    with x h1 h2 h3 h4 h5 h6
  rw [h1, h3, h4, h6, Pi.sub_apply, h2, h5, sub_sub_cancel_left, inner_neg_right, sub_neg_eq_add,
    sum_inner, inner_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right, real_inner_smul_right, ← add_assoc]
  rfl

omit [T2Space M] [SigmaCompactSpace M] in
/-- The part of order zero enters the formal adjoint by its adjoint. -/
theorem formalAdjoint_eq_add (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (K : ↥(frameSobolevJets W he)) :
    formalAdjoint hN γ B K =
      formalAdjoint hN γ 0 K + ContinuousLinearMap.adjoint B (jetValue he W K) := by
  rw [formalAdjoint, formalAdjoint, diracOperator_eq_add, diracOperator_eq_add (B := _ - _) K]
  simp only [_root_.sub_apply, map_zero, _root_.zero_apply]
  abel

omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- Multiplication by a cut-off is symmetric. -/
theorem inner_lpSmul (hθ : IsBoundedCutoff e θ) (f g : Lp V 2 (frameVolume e)) :
    ⟪lpSmul V hθ f, g⟫ = ⟪f, lpSmul V hθ g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpSmul hθ f, coeFn_lpSmul hθ g] with x h1 h2
  rw [h1, h2, real_inner_smul_left, real_inner_smul_right]

omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- The symbol of the formal adjoint is minus the adjoint of the symbol. -/
theorem inner_lpSymbol (hθ : IsBoundedCutoff e θ) (f : Lp W 2 (frameVolume e))
    (g : Lp V 2 (frameVolume e)) :
    ⟪lpSymbol he (fun i => -ContinuousLinearMap.adjoint (γ i)) hθ f, g⟫ =
      -⟪f, lpSymbol he γ hθ g⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpSymbol (he := he) (γ := fun i => -ContinuousLinearMap.adjoint (γ i)) hθ f,
    coeFn_lpSymbol (he := he) (γ := γ) hθ g] with x h1 h2
  rw [h1, h2, sum_inner, inner_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, _root_.neg_apply, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, mul_neg]

section Weak

variable [DecidableEq ι] {h : Lp W 2 (frameVolume e)} {k : Lp V 2 (frameVolume e)}

/-- **Cut-offs of weak solutions are of class `L²_1`.** -/
theorem exists_jet_smul_of_weakSolution (hγ : IsDiracSymbol γ)
    (hweak : ∀ J, ⟪h, diracOperator he γ 0 J⟫ = ⟪k, jetValue he V J⟫)
    (hθ : IsBoundedCutoff e θ) (hθc : HasCompactSupport θ) :
    ∃ K : ↥(frameSobolevJets W he), jetValue he W K = lpSmul W hθ h := by
  set ε := WithLp.prodContinuousLinearEquiv 2 ℝ V W
  set L₁ : V →L[ℝ] WithLp 2 (V × W) := ε.symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ V W
  set L₂ : W →L[ℝ] WithLp 2 (V × W) := ε.symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ V W
  set P₁ : WithLp 2 (V × W) →L[ℝ] V := ContinuousLinearMap.fst ℝ V W ∘L ε.toContinuousLinearMap
  set P₂ : WithLp 2 (V × W) →L[ℝ] W := ContinuousLinearMap.snd ℝ V W ∘L ε.toContinuousLinearMap
  have hP₂ : ∀ w, P₂ (L₂ w) = w := fun w => rfl
  choose G hG hGw using fun i => FrameDiracType.exists_isWeakFrameDeriv_smul_of_weakSolution he
    (σ := doubleSymbol γ) (fun i p q => doubleSymbol_skew γ i p q)
    (fun i j p => doubleSymbol_anticomm hγ i j p) (L₂.comp_memLp' (Lp.memLp h))
    (L₁.comp_memLp' (Lp.memLp k)) (fun φ hφ hφc => by
      obtain ⟨J, hJ⟩ := exists_jet_of_hasCompactSupport he (F := fun x => P₁ (φ x))
        (P₁.contMDiff.comp hφ) (hφc.comp_left (map_zero P₁))
      have h1 := hweak J
      rw [L2.inner_def, L2.inner_def] at h1
      refine Eq.trans (integral_congr_ae ?_) (h1.trans (integral_congr_ae ?_))
      · filter_upwards [coeFn_diracOperator_zero (γ := γ) J, hJ] with x hx hJx
        rw [hx, hJx]
        simp only [inner_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [frameDeriv_clm_apply e i P₁ (hφ.mdifferentiableAt (by simp)), WithLp.prod_inner_apply]
        show ⟪(0 : V), _⟫ + ⟪h x, γ i (frameDeriv e i φ x).fst⟫ = _
        rw [inner_zero_left, zero_add]
        rfl
      · filter_upwards [coeFn_jetValue he J, hJ] with x hx hJx
        rw [hx, hJx, WithLp.prod_inner_apply]
        show _ = ⟪k x, (φ x).fst⟫ + ⟪(0 : W), _⟫
        rw [inner_zero_left, add_zero]
        rfl) hθ.contMDiff hθc i
  have hval : MemLp (fun x => θ x • h x) 2 (frameVolume e) :=
    (Lp.memLp (lpSmul W hθ h)).ae_eq (coeFn_lpSmul hθ h)
  set F : M → W × (ι → W) := fun x => (θ x • h x, fun i => P₂ (G i x))
  have hFm : MemLp F 2 (frameVolume e) :=
    memLp_prod_iff.mpr ⟨hval, memLp_pi_iff.mpr fun i => P₂.comp_memLp' (hG i)⟩
  have hFd : ∀ i, IsWeakFrameDeriv he i (fun x => (F x).1) fun x => (F x).2 i := fun i =>
    ((hGw i).clm_comp P₂).congr (ae_of_all _ fun x => by
      show P₂ (θ x • L₂ (h x)) = θ x • h x
      rw [map_smul, hP₂]) (ae_eq_refl _)
  refine ⟨sobolevJetOf he F hFm hFd, Lp.ext ?_⟩
  filter_upwards [coeFn_jetValue he (sobolevJetOf he F hFm hFd), sobolevJetOf_ae he F hFm hFd,
    coeFn_lpSmul hθ h] with x h1 h2 h3
  rw [h1, h2, h3]

omit [DecidableEq ι] in
/-- The image of the cut-off of a weak solution under the formal adjoint. -/
theorem formalAdjoint_of_jetValue_eq {τ : M → ℝ} (hτ : IsExhaustion e τ)
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hweak : ∀ J, ⟪h, diracOperator he γ 0 J⟫ = ⟪k, jetValue he V J⟫)
    (hθ : IsBoundedCutoff e θ) {K : ↥(frameSobolevJets W he)}
    (hK : jetValue he W K = lpSmul W hθ h) :
    formalAdjoint hN γ 0 K = lpSmul V hθ k +
      lpSymbol he (fun i => -ContinuousLinearMap.adjoint (γ i)) hθ h := by
  refine sub_eq_zero.1 (eq_zero_of_forall_inner_jetValue he fun J => ?_)
  rw [inner_sub_left, inner_add_left, real_inner_comm, ← inner_diracOperator hτ hN, hK,
    real_inner_comm, inner_lpSmul, inner_lpSmul, inner_lpSymbol, ← jetValue_jetSmul, ← hweak,
    diracOperator_jetSmul hθ J (by simp), inner_add_right]
  ring

omit [DecidableEq ι] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- Cut-offs which settle at one converge on each function. -/
theorem tendsto_lpSmul {θ : ℕ → M → ℝ} (hθ : ∀ n, IsBoundedCutoff e (θ n))
    (hb : ∀ n x, |θ n x| ≤ 1) (h1 : ∀ x, ∀ᶠ n in atTop, θ n x = 1) (f : Lp V 2 (frameVolume e)) :
    Tendsto (fun n => lpSmul V (hθ n) f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ n, ‖lpSmul V (hθ n) f - f‖ ^ 2 = ∫ x, ‖θ n x • f x - f x‖ ^ 2 ∂frameVolume e :=
    fun n => norm_sq_eq_integral <| by
      filter_upwards [Lp.coeFn_sub (lpSmul V (hθ n) f) f, coeFn_lpSmul (hθ n) f] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
  have hlim : Tendsto (fun n => ∫ x, ‖θ n x • f x - f x‖ ^ 2 ∂frameVolume e) atTop (𝓝 0) := by
    rw [← integral_zero M ℝ]
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * ‖f x‖) ^ 2) (fun n => ?_)
      ((Lp.memLp f).norm.const_mul 2).integrable_sq (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · exact (((Lp.memLp (lpSmul V (hθ n) f)).ae_eq (coeFn_lpSmul (hθ n) f)).1.sub
        (Lp.memLp f).1).norm.pow 2
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      rw [norm_smul, Real.norm_eq_abs, two_mul]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hb n x)) le_rfl
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1 x] with n hn
      rw [hn, one_smul, sub_self, norm_zero, zero_pow two_ne_zero]
  have h2 := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at h2
  exact h2.congr fun n => by rw [Function.comp_apply, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Weak solutions are solutions.**  A square integrable function `h` with
`⟪h, T u⟫ = ⟪k, u⟫` for all `u` of class `L²_1` is of class `L²_1`, and `k` is its image under the
formal adjoint. -/
theorem exists_jet_of_weakSolution {τ : M → ℝ} (hτ : IsExhaustion e τ) (hγ : IsDiracSymbol γ)
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hweak : ∀ J, ⟪h, diracOperator he γ B J⟫ = ⟪k, jetValue he V J⟫) :
    ∃ K, jetValue he W K = h ∧ formalAdjoint hN γ B K = k := by
  have := completeSpace_frameSobolevJets (V := W) he
  set k₀ := k - ContinuousLinearMap.adjoint B h
  have hweak₀ : ∀ J, ⟪h, diracOperator he γ 0 J⟫ = ⟪k₀, jetValue he V J⟫ := fun J => by
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, ← hweak,
      diracOperator_eq_add (B := B) J, inner_add_right, add_sub_cancel_right]
  obtain ⟨ψ, C, hC, -, -, hc, hb, h0, h1⟩ := hτ.exists_cutoffs
  have hcs : ∀ n, HasCompactSupport fun x => ψ n (τ x) := fun n => hτ.hasCompactSupport_comp (h0 n)
  choose K hK using fun n => exists_jet_smul_of_weakSolution hγ hweak₀ (hc n) (hcs n)
  set L := (formalAdjoint hN γ 0).prod (jetValue he W)
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, ∀ a, ‖a‖ ≤ A * ‖L a‖ := by
    set B₁ := ContinuousLinearMap.adjoint
        (0 : Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e)) -
      fieldMulL (frameVolume e) _ (memLp_top_divergence hN γ)
    set A := diracConstant (fun i => -ContinuousLinearMap.adjoint (γ i)) N * (1 + ‖B₁‖)
    have hA0 : 0 ≤ A := mul_nonneg (diracConstant_pos _ N).le (by positivity)
    refine ⟨(A * 2).toNNReal, fun a => (norm_le_diracOperator hτ hγ.adjoint hN B₁ a).trans ?_⟩
    rw [Real.coe_toNNReal _ (by positivity), mul_assoc A 2]
    exact mul_le_mul_of_nonneg_left ((add_le_add (norm_fst_le (L a)) (norm_snd_le (L a))).trans_eq
      (two_mul _).symm) hA0
  have hcl : IsClosed (Set.range L) :=
    (AddMonoidHomClass.antilipschitz_of_bound L hA).isClosed_range L.uniformContinuous
  have hev : ∀ x, ∀ᶠ n in atTop, ψ n (τ x) = 1 := fun x => by
    obtain ⟨m, hm⟩ := exists_nat_ge (τ x)
    filter_upwards [eventually_ge_atTop m] with n hn
    exact h1 n _ (hm.trans (by exact_mod_cast Nat.le_succ_of_le hn))
  have hzero : Tendsto (fun n => lpSymbol he (fun i => -ContinuousLinearMap.adjoint (γ i)) (hc n) h)
      atTop (𝓝 0) := by
    set S := ∑ i, ‖-ContinuousLinearMap.adjoint (γ i)‖
    refine squeeze_zero_norm (a := fun n : ℕ => C / (n + 1) * S * ‖h‖) (fun n =>
      norm_fieldMulL_apply_le _ _ (ae_of_all _ fun x _ => ?_)) ?_
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hb n x).2 i) (norm_nonneg _)
    · have h2 := ((tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)
        ).mul_const (S * ‖h‖)
      rw [zero_mul] at h2
      refine h2.congr fun n => ?_
      simp [mul_assoc]
  have hmem : (k₀, h) ∈ Set.range L := by
    refine hcl.mem_of_tendsto (b := atTop) (f := fun n => L (K n)) ?_
      (Eventually.of_forall fun n => mem_range_self _)
    refine Tendsto.prodMk_nhds ?_ ((tendsto_lpSmul hc (fun n x => (hb n x).1) hev h).congr
      fun n => (hK n).symm)
    have h2 := (tendsto_lpSmul hc (fun n x => (hb n x).1) hev k₀).add hzero
    rw [add_zero] at h2
    exact h2.congr fun n => (formalAdjoint_of_jetValue_eq hτ hN hweak₀ (hc n) (hK n)).symm
  obtain ⟨a, ha⟩ := hmem
  have ha1 : jetValue he W a = h := congrArg Prod.snd ha
  have ha2 : formalAdjoint hN γ 0 a = k₀ := congrArg Prod.fst ha
  exact ⟨a, ha1, by rw [formalAdjoint_eq_add, ha1, ha2, sub_add_cancel]⟩

/-- **An operator of Dirac type and its formal adjoint are an adjoint pair.** -/
theorem isAdjointPair_diracOperator {τ : M → ℝ} (hτ : IsExhaustion e τ) (hγ : IsDiracSymbol γ)
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (B : Lp V 2 (frameVolume e) →L[ℝ] Lp W 2 (frameVolume e)) :
    IsAdjointPair (jetValue he V) (diracOperator he γ B) (jetValue he W)
      (formalAdjoint hN γ B) where
  injective := injective_jetValue he
  injective' := injective_jetValue he
  inner_eq := inner_diracOperator hτ hN
  exists_eq _ _ := exists_jet_of_weakSolution hτ hγ hN

end Weak

end FurtherProofs.PropertyP
