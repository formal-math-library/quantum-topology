/-
Approximation of bounded functions of local class `L²_1` by bounded smooth functions.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Pregluing
import Canon.Lemmas.Gauge.Patching.Extraction
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.LocalJet
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Bounded approximation

A function of local class `L²_1` with values in the unit ball is approximated, in `L²` on compact
sets with its derivatives and almost everywhere, by smooth functions with one bound.

## Main results

* `FurtherProofs.PropertyP.convergesInMean_clm_apply`: bounded fields of linear maps and
  convergence in the mean.
* `FurtherProofs.PropertyP.IsLocalJet.exists_approx_bounded`: the approximation.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Mean

variable {X V W : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Bounded fields of linear maps** carry a sequence which converges in the mean to another one,
if their values at the limit converge almost everywhere. -/
theorem convergesInMean_clm_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {L : ℕ → X → V →L[ℝ] W}
    (hL : ∀ n, AEStronglyMeasurable (L n) ν) {C : ℝ} (hC : ∀ n, ∀ᵐ x ∂ν, ‖L n x‖ ≤ C)
    {G : ℕ → X → V} {g : X → V} (hG : ConvergesInMean p ν G g) {f : X → W}
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n => L n x (g x)) atTop (𝓝 (f x))) :
    ConvergesInMean p ν (fun n x => L n x (G n x)) f := by
  have hm : ∀ (n : ℕ) {a : X → V}, MemLp a p ν → MemLp (fun x => L n x (a x)) p ν := fun n _ ha =>
    ha.of_le_mul (c := C) ((ContinuousLinearMap.apply ℝ W : V →L[ℝ] (V →L[ℝ] W) →L[ℝ] W).flip
      |>.aestronglyMeasurable_comp₂ (hL n) ha.1) ((hC n).mono fun x hx =>
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  have hle : ∀ n, ∀ᵐ x ∂ν, ‖L n x (g x)‖ ≤ C * ‖g x‖ := fun n => (hC n).mono fun x hx =>
    ((L n x).le_opNorm (g x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hfC : ∀ᵐ x ∂ν, ‖f x‖ ≤ C * ‖g x‖ := by
    filter_upwards [hlim, ae_all_iff.2 hle] with x hx hx'
    exact le_of_tendsto hx.norm (Eventually.of_forall hx')
  have hf : MemLp f p ν := hG.2.1.of_le_mul
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm n hG.2.1).1) hlim) hfC
  have hnull : ConvergesInMean p ν (fun n x => L n x (g x) - f x) 0 := by
    refine ⟨fun n => (hm n hG.2.1).sub hf, MemLp.zero, ?_⟩
    simp only [sub_zero]
    refine FloerAnalysis.GLUA.tendsto_eLpNorm_zero_of_dominated
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp (hG.2.1.norm.const_mul (2 * C))
      (Eventually.of_forall fun n => ((hm n hG.2.1).sub hf).1)
      (Eventually.of_forall fun n => ?_) (hlim.mono fun x hx => by simpa using hx.sub_const (f x))
    filter_upwards [hle n, hfC] with x hx hx'
    linarith [norm_sub_le (L n x (g x)) (f x)]
  have hdiff : ConvergesInMean p ν (fun n x => L n x (G n x - g x)) 0 := by
    refine ⟨fun n => hm n ((hG.1 n).sub hG.2.1), MemLp.zero, ?_⟩
    simp only [sub_zero]
    refine SobolevEmbedding.tendsto_zero_of_le_mul (C := C.toNNReal) (fun n =>
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := G n - g) ((hC n).mono fun x hx => ?_) p)
      hG.2.2
    refine NNReal.coe_le_coe.1 (((L n x).le_opNorm _).trans ?_)
    exact mul_le_mul_of_nonneg_right (hx.trans (Real.le_coe_toNNReal C)) (norm_nonneg _)
  refine ((hdiff.add hnull).add (.const hf)).congr (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)
  · simp only [Pi.add_apply, map_sub]
    abel
  · simp

/-- A continuous field of linear maps preserves convergence in the mean on a compact set. -/
theorem convergesInMean_field [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]
    [SecondCountableTopologyEither X (V →L[ℝ] W)] {L : X → V →L[ℝ] W} (hL : Continuous L)
    {K : Set X} (hK : IsCompact K) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {G : ℕ → X → V}
    {g : X → V} (hG : ConvergesInMean p (ν.restrict K) G g) :
    ConvergesInMean p (ν.restrict K) (fun n x => L x (G n x)) fun x => L x (g x) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hL.continuousOn
  exact convergesInMean_clm_apply hp (L := fun _ => L) (fun _ => hL.aestronglyMeasurable)
    (fun _ => (ae_restrict_mem hK.measurableSet).mono hC) hG
    (ae_of_all _ fun _ => tendsto_const_nhds)

end Mean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A sequence which converges on compact sets has a subsequence converging almost everywhere. -/
theorem ConvergesLocally.exists_subseq_ae [LocallyCompactSpace M] {μ : Measure M} {F : ℕ → M → V}
    {f : M → V} (h : ConvergesLocally 2 μ F f) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x)) := by
  let K : CompactExhaustion M := default
  obtain ⟨φ, hφ, hall⟩ := SmoothConvergence.exists_diagonal_subseq
    (P := fun m φ => ∀ᵐ x ∂μ.restrict (K m), Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x)))
    (fun m φ hφ => by
      obtain ⟨h1, h2, h3⟩ := h _ (K.isCompact m)
      exact (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => (h1 (φ n)).1) h2.1
        (h3.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae)
    (fun m φ φ' σ h1 hσ heq => h1.mono fun x hx => (hx.comp hσ).congr' (by
      filter_upwards [heq] with n hn
      simp only [Function.comp_apply, hn]))
  refine ⟨φ, hφ, ?_⟩
  have h1 : ∀ᵐ x ∂μ, ∀ m, x ∈ K m → Tendsto (fun n => F (φ n) x) atTop (𝓝 (f x)) :=
    ae_all_iff.2 fun m => (ae_restrict_iff' (K.isCompact m).measurableSet).1 (hall m)
  filter_upwards [h1] with x hx
  obtain ⟨m, hm⟩ := K.exists_mem x
  exact hx m hm

/-- A smooth map of `V` with bounded values and bounded derivative which is the identity near the
unit ball. -/
private theorem exists_truncation : ∃ (Ψ : V → V) (C : ℝ≥0), ContDiff ℝ ∞ Ψ ∧ (∀ v, ‖Ψ v‖ ≤ 2) ∧
    (∀ v, ‖fderiv ℝ Ψ v‖ ≤ C) ∧ ∀ v : V, ‖v‖ ≤ 1 → Ψ =ᶠ[𝓝 v] id := by
  let χ : ContDiffBump (0 : V) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  have hs : ContDiff ℝ ∞ fun v : V => χ v • v := χ.contDiff.smul contDiff_id
  have hc : HasCompactSupport fun v : V => χ v • v := χ.hasCompactSupport.smul_right
  obtain ⟨C, hC⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hs.continuous_fderiv (by simp))
  refine ⟨fun v => χ v • v, C.toNNReal, hs, fun v => ?_, fun v =>
    (hC v).trans (Real.le_coe_toNNReal C), fun v hv => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
    by_cases h : v ∈ Metric.ball (0 : V) 2
    · exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (mem_ball_zero_iff.1 h).le
    · rw [χ.zero_of_le_dist (not_lt.1 fun h1 => h (Metric.mem_ball.2 h1)), zero_mul]
      norm_num
  · have h1 : v ∈ Metric.ball (0 : V) (3 / 2) := mem_ball_zero_iff.2 (by linarith)
    filter_upwards [Metric.isOpen_ball.mem_nhds h1] with y hy
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul, id]

/-- **Bounded functions are approximated by bounded smooth functions.** -/
theorem IsLocalJet.exists_approx_bounded {f : M → V} {g : ι → M → V} (h : IsLocalJet he f g)
    (hf : ∀ x, ‖f x‖ ≤ 1) : ∃ w : ℕ → M → V, (∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (w n)) ∧
      (∀ n x, ‖w n x‖ ≤ 2) ∧ (∀ᵐ x ∂frameVolume e, Tendsto (fun n => w n x) atTop (𝓝 (f x))) ∧
      ConvergesLocally 2 (frameVolume e) w f ∧
      ∀ i, ConvergesLocally 2 (frameVolume e) (fun n => frameDeriv e i (w n)) (g i) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨v₀, hv₀, hv₁, hv₂⟩ := h.exists_approx
  obtain ⟨φ, hφ, hae⟩ := hv₁.exists_subseq_ae
  obtain ⟨Ψ, C, hΨ, hΨ2, hΨC, hΨ1⟩ := exists_truncation (V := V)
  have hΨf : ∀ x, Ψ (f x) = f x := fun x => (hΨ1 _ (hf x)).self_of_nhds
  have hDf : ∀ x, fderiv ℝ Ψ (f x) = ContinuousLinearMap.id ℝ V := fun x => by
    rw [(hΨ1 _ (hf x)).fderiv_eq, fderiv_id]
  have hw : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ fun x => Ψ (v₀ (φ n) x) := fun n =>
    hΨ.contMDiff.comp (hv₀ (φ n))
  have hlim : ∀ᵐ x ∂frameVolume e, Tendsto (fun n => Ψ (v₀ (φ n) x)) atTop (𝓝 (f x)) := by
    filter_upwards [hae] with x hx
    have h1 := (hΨ.continuous.tendsto _).comp hx
    rwa [hΨf] at h1
  refine ⟨fun n x => Ψ (v₀ (φ n) x), hw, fun n x => hΨ2 _, hlim, fun K hK => ?_, fun i K hK => ?_⟩
  · have : IsFiniteMeasure ((frameVolume e).restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine ⟨fun n => MemLp.of_bound (hw n).continuous.aestronglyMeasurable 2
      (ae_of_all _ fun x => hΨ2 _), h.memLp K hK, ?_⟩
    refine FloerAnalysis.GLUA.tendsto_eLpNorm_zero_of_dominated two_ne_zero ENNReal.ofNat_ne_top
      (memLp_const (3 : ℝ)) (Eventually.of_forall fun n =>
        (hw n).continuous.aestronglyMeasurable.sub (h.memLp K hK).1)
      (Eventually.of_forall fun n => ae_of_all _ fun x => ?_) ?_
    · rw [Pi.sub_apply]
      linarith [norm_sub_le (Ψ (v₀ (φ n) x)) (f x), hΨ2 (v₀ (φ n) x), hf x]
    · filter_upwards [ae_restrict_of_ae hlim] with x hx
      simpa using hx.sub_const (f x)
  · have hD : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv (by simp)
    refine (convergesInMean_clm_apply (p := 2) (ν := (frameVolume e).restrict K)
      ENNReal.ofNat_ne_top (L := fun n x => fderiv ℝ Ψ (v₀ (φ n) x))
      (fun n => (hD.comp (hv₀ (φ n)).continuous).aestronglyMeasurable)
      (fun n => ae_of_all _ fun x => hΨC _) (G := fun n => frameDeriv e i (v₀ (φ n)))
      (g := g i) ⟨fun n => (hv₂ i K hK).1 (φ n), (hv₂ i K hK).2.1,
        (hv₂ i K hK).2.2.comp hφ.tendsto_atTop⟩ ?_).congr (fun n => ae_of_all _ fun x => ?_)
      (ae_eq_refl _)
    · filter_upwards [ae_restrict_of_ae hae] with x hx
      have h1 := ((ContinuousLinearMap.apply ℝ V (g i x)).continuous.tendsto _).comp
        ((hD.tendsto _).comp hx)
      rwa [hDf] at h1
    · have h2 := (hasMFDerivAt_iff_hasFDerivAt.2 (hΨ.differentiable (by simp)
        (v₀ (φ n) x)).hasFDerivAt).comp x
          ((hv₀ (φ n)).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
      exact (congrArg (fun L : TangentSpace I x →L[ℝ] V => L (e i x)) h2.mfderiv).symm

end FurtherProofs.PropertyP
