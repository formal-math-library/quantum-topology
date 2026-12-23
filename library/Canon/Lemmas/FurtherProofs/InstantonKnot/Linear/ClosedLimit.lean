/-
Limits of smooth sections over closed manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Mean

/-!
# Limits of smooth sections over closed manifolds

Let `D` be an operator of Dirac type over a closed manifold.  Sections `u k` such that `u k` and
`D (u k)` are bounded have a subsequence that converges in `L²`.  If `u k` and `D (u k)` converge in
`L²`, so do the derivatives of `u k`.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_subseq_convergesInMean`: the subsequence.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_gradient_convergesInMean`: the derivatives
  converge.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Convergence in square mean as convergence in `L²`. -/
theorem tendsto_of_convergesInMean {M X : Type*} [MeasurableSpace M] {ν : Measure M}
    [NormedAddCommGroup X] {v : ℕ → M → X} {w : M → X} {K : ℕ → Lp X 2 ν}
    (hv : ConvergesInMean 2 ν v w) (hK : ∀ k, K k =ᵐ[ν] v k) :
    Tendsto K atTop (𝓝 (hv.2.1.toLp w)) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 <| hv.2.2.congr fun k =>
    eLpNorm_congr_ae ((hK k).sub hv.2.1.coeFn_toLp).symm

theorem convergesInMean_of_tendsto {M X : Type*} [MeasurableSpace M] {ν : Measure M}
    [NormedAddCommGroup X] {v : ℕ → M → X} {K : ℕ → Lp X 2 ν} {L : Lp X 2 ν}
    (h : Tendsto K atTop (𝓝 L)) (hK : ∀ k, K k =ᵐ[ν] v k) : ConvergesInMean 2 ν v L :=
  ConvergesInMean.congr ⟨fun _ => Lp.memLp _, Lp.memLp L,
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 h⟩ hK (ae_eq_refl _)

namespace IsParallelSymbol

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V} {F' : MetricBundle T W}
  (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) {u : ℕ → M → V}
  (hu : ∀ k, F.IsSmooth (u k))
include h hγ hu

/-- **Compactness**: bounded sections with bounded images have a convergent subsequence. -/
theorem exists_subseq_convergesInMean {C : ℝ}
    (hC : ∀ k x, ‖u k x‖ ≤ C ∧ ‖∑ i, γ i (F.deriv i (u k) x)‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (f : M → V), StrictMono φ ∧ ConvergesInMean 2 T.volume (fun k => u (φ k)) f ∧
      ∀ᵐ x ∂T.volume, Tendsto (fun k => u (φ k) x) atTop (𝓝 (f x)) := by
  obtain ⟨N, hN⟩ := F.exists_isCurvatureBound
  choose J hJ using fun k => (hu k).exists_isJet (HasCompactSupport.of_compactSpace (u k))
  set c := (measureUnivNNReal T.volume : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * |C|
  have h1 (k : ℕ) : ‖J k‖ ≤
      c + (1 + n ^ 2 * N + ‖(0 : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume)‖) * c := by
    refine (h.norm_le_diracOperator hγ hN 0 (J k)).trans (add_le_add ?_
      (mul_le_mul_of_nonneg_left ?_ (by have := hN.nonneg; positivity)))
    · refine Lp.norm_le_of_ae_bound (abs_nonneg C) ?_
      filter_upwards [(hJ k).coeFn_diracOperator γ] with x hx
      rw [hx]
      exact (hC k x).2.trans (le_abs_self C)
    · refine Lp.norm_le_of_ae_bound (abs_nonneg C) ?_
      filter_upwards [(hJ k).fst_ae_eq] with x hx
      exact (congrArg norm hx).trans_le ((hC k x).1.trans (le_abs_self C))
  obtain ⟨f, -, φ, hφ, hf⟩ :=
    (F.isCompactOperator_jetValue.isCompact_closure_image_closedBall _).tendsto_subseq
      fun k => subset_closure (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (h1 k)))
  have h2 : ConvergesInMean 2 T.volume (fun k => u (φ k)) f :=
    convergesInMean_of_tendsto hf fun k => (hJ (φ k)).fst_ae_eq
  obtain ⟨ψ, hψ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun k => (h2.1 k).1)
    h2.2.1.1 h2.2.2).exists_seq_tendsto_ae
  exact ⟨φ ∘ ψ, f, hφ.comp hψ, ⟨fun k => h2.1 (ψ k), h2.2.1, h2.2.2.comp hψ.tendsto_atTop⟩, hae⟩

/-- **Convergence of the derivatives** of a convergent sequence with convergent images. -/
theorem exists_gradient_convergesInMean {f : M → V} {g : M → W}
    (hf : ConvergesInMean 2 T.volume u f)
    (hg : ConvergesInMean 2 T.volume (fun k x => ∑ i, γ i (F.deriv i (u k) x)) g) :
    ∃ a, ConvergesInMean 2 T.volume (fun k => F.gradient (u k)) a := by
  obtain ⟨N, hN⟩ := F.exists_isCurvatureBound
  choose J hJ using fun k => (hu k).exists_isJet (HasCompactSupport.of_compactSpace (u k))
  have h1 : Tendsto (fun k => F.jetValue (J k)) atTop (𝓝 (hf.2.1.toLp f)) :=
    tendsto_of_convergesInMean hf fun k => (hJ k).fst_ae_eq
  have h2 : Tendsto (fun k => F.diracOperator γ 0 (J k)) atTop (𝓝 (hg.2.1.toLp g)) :=
    tendsto_of_convergesInMean hg fun k => (hJ k).coeFn_diracOperator γ
  set L := (F.diracOperator γ 0).prod F.jetValue
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, ∀ a, ‖a‖ ≤ A * ‖L a‖ := by
    have hA0 : 0 ≤ 1 + (1 + n ^ 2 * N + ‖(0 : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume)‖) := by
      have := hN.nonneg
      positivity
    refine ⟨.mk _ hA0, fun a => (h.norm_le_diracOperator hγ hN 0 a).trans ?_⟩
    rw [NNReal.coe_mk, one_add_mul]
    exact add_le_add (norm_fst_le (L a)) (mul_le_mul_of_nonneg_left (norm_snd_le (L a))
      (by have := hN.nonneg; positivity))
  have hL := (AddMonoidHomClass.antilipschitz_of_bound L hA).isClosedEmbedding L.uniformContinuous
  have h3 : Tendsto (fun k => L (J k)) atTop (𝓝 (hg.2.1.toLp g, hf.2.1.toLp f)) := h2.prodMk_nhds h1
  obtain ⟨K, hK⟩ := hL.isClosed_range.mem_of_tendsto h3 (.of_forall fun k => mem_range_self (J k))
  have h4 : Tendsto J atTop (𝓝 K) := hL.isEmbedding.tendsto_nhds_iff.2 (hK ▸ h3)
  exact ⟨F.jetGradient K, convergesInMean_of_tendsto ((F.jetGradient.continuous.tendsto K).comp h4)
    fun k => (hJ k).snd_ae_eq⟩

end IsParallelSymbol

end FurtherProofs.InstantonKnot
