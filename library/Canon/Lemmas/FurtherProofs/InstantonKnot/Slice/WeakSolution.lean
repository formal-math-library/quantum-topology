/-
Weak solutions of systems of first order between metric bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Green
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Mean

/-!
# Weak solutions of systems of first order

The equation `∑ i, γ i (∇ i f) = h`, with a parallel symbol `γ`, has a weak form in which all
derivatives fall on a test section.  It passes to limits in the mean of order one on compact sets.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsWeakSolution F' γ f h`: the weak form.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.isWeakSolution`: smooth sections.
* `FurtherProofs.InstantonKnot.MetricBundle.IsWeakSolution.of_convergesLocally`: limits.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The integrals of the products with an essentially bounded function with compact support
converge. -/
theorem tendsto_integral_bilin {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (B : V →L[ℝ] V' →L[ℝ] ℝ) {a : X → V}
    (ha : MemLp a ∞ μ) (hc : HasCompactSupport a) {u : ℕ → X → V'} {f : X → V'}
    (hu : ConvergesLocally 1 μ u f) :
    Integrable (fun x => B (a x) (f x)) μ ∧ (∀ k, Integrable (fun x => B (a x) (u k x)) μ) ∧
      Tendsto (fun k => ∫ x, B (a x) (u k x) ∂μ) atTop (𝓝 (∫ x, B (a x) (f x) ∂μ)) := by
  have h0 : ∀ x ∉ tsupport a, a x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨h1, h2, h3⟩ := (convergesInMean_top_bilin B (ha.restrict _)
    (hu _ hc.isCompact)).of_restrict (isClosed_tsupport a).measurableSet
      (fun k x hx => by rw [h0 x hx, map_zero, zero_apply])
      fun x hx => by rw [h0 x hx, map_zero, zero_apply]
  have h4 := fun k => memLp_one_iff_integrable.1 (h1 k)
  exact ⟨memLp_one_iff_integrable.1 h2, h4, tendsto_integral_of_L1' _ h2.1 (.of_forall h4) h3⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {γ : Fin n → V →L[ℝ] W}
  {F : MetricBundle T V} {F' : MetricBundle T W} {f f' : M → V} {h h' : M → W}

/-- The section `f` solves the equation `∑ i, γ i (∇ i f) = h` in the weak sense, for a parallel
symbol `γ`.  For these symbols the derivatives move to the test section without a term for the
divergence of the frame, so that smooth solutions are weak ones (`IsParallelSymbol.isWeakSolution`).
For other symbols, which are not excluded here, this is not the weak form of the equation. -/
def MetricBundle.IsWeakSolution (F' : MetricBundle T W) (γ : Fin n → V →L[ℝ] W) (f : M → V)
    (h : M → W) : Prop :=
  ∀ ψ : M → W, F'.IsSmooth ψ → HasCompactSupport ψ →
    ∫ x, ⟪h x, ψ x⟫ ∂T.volume = -∫ x, ∑ i, ⟪γ i (f x), F'.deriv i ψ x⟫ ∂T.volume

/-- **Smooth sections.** -/
theorem IsParallelSymbol.isWeakSolution [BoundarylessManifold I M] [SigmaCompactSpace M]
    [T2Space M] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (hγ : IsParallelSymbol F F' γ)
    (hf : F.IsSmooth f) : F'.IsWeakSolution γ f fun x => ∑ i, γ i (F.deriv i f x) :=
  fun ψ hψ hc => by
    simp only [hγ.integral_inner hf hψ (.inr hc), inner_sum,
      ContinuousLinearMap.adjoint_inner_right]

namespace MetricBundle

/-- Sections which agree almost everywhere. -/
theorem IsWeakSolution.congr (hfh : F'.IsWeakSolution γ f h) (hf : f =ᵐ[T.volume] f')
    (hh : h =ᵐ[T.volume] h') : F'.IsWeakSolution γ f' h' := fun ψ hψ hc => by
  refine Eq.trans (integral_congr_ae ?_) ((hfh ψ hψ hc).trans (congrArg _ (integral_congr_ae ?_)))
  · filter_upwards [hh] with x hx
    rw [hx]
  · filter_upwards [hf] with x hx
    rw [hx]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The weak form as an equation between integrals against test functions. -/
theorem isWeakSolution_iff : F'.IsWeakSolution γ f h ↔
    ∀ ψ : M → W, F'.IsSmooth ψ → HasCompactSupport ψ →
      ∫ x, innerSL ℝ (ψ x) (h x) ∂T.volume = -∫ x, innerSL ℝ
        (∑ i, ContinuousLinearMap.adjoint (γ i) (F'.deriv i ψ x)) (f x) ∂T.volume := by
  simp only [IsWeakSolution, innerSL_apply_apply, sum_inner,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

variable [T2Space M] [BoundarylessManifold I M]

/-- The test functions are essentially bounded and have compact support. -/
private theorem memLp_adjoint {ψ : M → W} (hψ : F'.IsSmooth ψ) (hc : HasCompactSupport ψ)
    (γ : Fin n → V →L[ℝ] W) :
    MemLp (fun x => ∑ i, ContinuousLinearMap.adjoint (γ i) (F'.deriv i ψ x)) ∞ T.volume ∧
      HasCompactSupport fun x => ∑ i, ContinuousLinearMap.adjoint (γ i) (F'.deriv i ψ x) :=
  ⟨memLp_finsetSum _ fun i _ => (ContinuousLinearMap.adjoint (γ i)).comp_memLp'
    (hψ.memLp_deriv ∞ hc i), HasCompactSupport.intro hc fun x hx => by
      simp [deriv_eq_zero_of_notMem_tsupport _ hx]⟩

namespace IsWeakSolution

/-- **Weak solutions pass to limits** in the mean on compact sets. -/
theorem of_convergesLocally {u : ℕ → M → V} {k : ℕ → M → W}
    (huk : ∀ m, F'.IsWeakSolution γ (u m) (k m)) (hu : ConvergesLocally 1 T.volume u f)
    (hk : ConvergesLocally 1 T.volume k h) : F'.IsWeakSolution γ f h := by
  refine isWeakSolution_iff.2 fun ψ hψ hc => ?_
  obtain ⟨h1, h2⟩ := memLp_adjoint hψ hc γ
  exact tendsto_nhds_unique (tendsto_integral_bilin (innerSL ℝ) (hψ.memLp ∞ hc) hc hk).2.2
    ((tendsto_integral_bilin (innerSL ℝ) h1 h2 hu).2.2.neg.congr fun m =>
      (isWeakSolution_iff.1 (huk m) ψ hψ hc).symm)

/-- The difference of two weak solutions. -/
theorem sub (hfh : F'.IsWeakSolution γ f h) (hfh' : F'.IsWeakSolution γ f' h')
    (hf : ∀ K : Set M, IsCompact K → MemLp f 1 (T.volume.restrict K))
    (hf' : ∀ K : Set M, IsCompact K → MemLp f' 1 (T.volume.restrict K))
    (hh : ∀ K : Set M, IsCompact K → MemLp h 1 (T.volume.restrict K))
    (hh' : ∀ K : Set M, IsCompact K → MemLp h' 1 (T.volume.restrict K)) :
    F'.IsWeakSolution γ (fun x => f x - f' x) fun x => h x - h' x := by
  refine isWeakSolution_iff.2 fun ψ hψ hc => ?_
  obtain ⟨h1, h2⟩ := memLp_adjoint hψ hc γ
  have h3 : ∀ {g : M → W}, (∀ K : Set M, IsCompact K → MemLp g 1 (T.volume.restrict K)) →
      Integrable (fun x => innerSL ℝ (ψ x) (g x)) T.volume := fun hg =>
    (tendsto_integral_bilin (innerSL ℝ) (hψ.memLp ∞ hc) hc fun K hK => .const (hg K hK)).1
  have h4 : ∀ {g : M → V}, (∀ K : Set M, IsCompact K → MemLp g 1 (T.volume.restrict K)) →
      Integrable (fun x => innerSL ℝ (∑ i, ContinuousLinearMap.adjoint (γ i)
        (F'.deriv i ψ x)) (g x)) T.volume := fun hg =>
    (tendsto_integral_bilin (innerSL ℝ) h1 h2 fun K hK => .const (hg K hK)).1
  have h5 := isWeakSolution_iff.1 hfh ψ hψ hc
  have h6 := isWeakSolution_iff.1 hfh' ψ hψ hc
  simp only [(innerSL ℝ _).map_sub]
  rw [integral_sub (h3 hh) (h3 hh'), integral_sub (h4 hf) (h4 hf'), h5, h6]
  ring

end IsWeakSolution

end MetricBundle

end FurtherProofs.InstantonKnot
