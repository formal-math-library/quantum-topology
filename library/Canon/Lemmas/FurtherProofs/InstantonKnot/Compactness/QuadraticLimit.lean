/-
Limits of solutions of quadratic equations over closed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ClosedLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.InteriorBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.BoundedApprox

/-!
# Limits of solutions of quadratic equations

Let `D` be an operator of Dirac type over a closed four-manifold and let `q` be a parallel pairing.
A bounded sequence of smooth sections for which `D u + q u u` converges uniformly to a smooth
section `κ` has a subsequence which converges uniformly to a smooth solution of `D v + q v v = κ`.

## Main result

* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_subseq_tendstoUniformly`
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Bounded sequences which converge almost everywhere converge in mean. -/
private theorem convergesInMean_of_ae_bound {X V : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {u : ℕ → X → V} (hu : ∀ n, AEStronglyMeasurable (u n) ν) {C : ℝ}
    (hC : ∀ n x, ‖u n x‖ ≤ C) {f : X → V}
    (h : ∀ᵐ x ∂ν, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : ConvergesInMean p ν u f := by
  have h1 : ConvergesInMean p ν (fun _ _ => (1 : ℝ)) fun _ => 1 := .const (memLp_const 1)
  refine (PropertyP.convergesInMean_clm_apply hp (C := C)
    (L := fun n x => ContinuousLinearMap.toSpanSingleton ℝ (u n x))
    (fun n => (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable
      (hu n)) (fun n => ae_of_all _ fun x => ?_) h1 (f := f) ?_).congr
    (fun n => ae_of_all _ fun x => ?_) (ae_eq_refl _)
  · simpa using hC n x
  · simpa using h
  · simp

/-- Quadratic maps between spaces of finite dimension are continuous and have bounds. -/
private theorem exists_norm_apply_self_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (q : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    (Continuous fun p => q p p) ∧ ∃ B, ∀ p, ‖q p p‖ ≤ B * ‖p‖ ^ 2 := by
  have h := q.toContinuousBilinearMap.continuous₂.comp (continuous_id.prodMk continuous_id)
  refine ⟨h, ‖q.toContinuousBilinearMap‖, fun p => ?_⟩
  rw [sq, ← mul_assoc]
  exact q.toContinuousBilinearMap.le_opNorm₂ p p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [Nonempty M]
  {T : MetricFrame I M 4} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {γ : Fin 4 → V →L[ℝ] W} {F : MetricBundle T V} {F' : MetricBundle T W}
  {q : V →ₗ[ℝ] V →ₗ[ℝ] W} {u : ℕ → M → V} {κ : M → W}

/-- **Compactness of solutions** of quadratic equations of Dirac type on closed four-manifolds. -/
theorem IsParallelSymbol.exists_subseq_tendstoUniformly (h : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) (hq : IsParallelPairing F F F' q) (hu : ∀ k, F.IsSmooth (u k)) {C : ℝ}
    (hC : ∀ k x, ‖u k x‖ ≤ C) (hκ : F'.IsSmooth κ)
    (heq : TendstoUniformly (fun k x => ∑ i, γ i (F.deriv i (u k) x) + q (u k x) (u k x)) κ atTop) :
    ∃ (φ : ℕ → ℕ) (v : M → V), StrictMono φ ∧ F.IsSmooth v ∧
      (∀ x, ∑ i, γ i (F.deriv i v x) + q (v x) (v x) = κ x) ∧
        TendstoUniformly (fun k => u (φ k)) v atTop := by
  obtain ⟨hqc, Q, hQ⟩ := exists_norm_apply_self_le q
  have hD {w : M → V} (hw : F.IsSmooth w) : F'.IsSmooth fun x => ∑ i, γ i (F.deriv i w x) :=
    (congrArg F'.IsSmooth (funext fun _ => symbolMap_apply γ _)).mp
      ((isParallelSymbol_iff.1 h).isSmooth (MetricBundle.isSmooth_gradient hw))
  -- the images are bounded
  obtain ⟨B, hB⟩ := (isCompact_range hκ.continuous_norm).bddAbove
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 heq 1 one_pos)
  set B' := max C (B + 1 + |Q| * C ^ 2)
  have hDu (k : ℕ) (x : M) : ‖u (k + N) x‖ ≤ B' ∧
      ‖∑ i, γ i (F.deriv i (u (k + N)) x)‖ ≤ B' := by
    refine ⟨(hC _ x).trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
    have h1 := (hN (k + N) (N.le_add_left k) x).le
    rw [dist_eq_norm'] at h1
    have h2 : ‖q (u (k + N) x) (u (k + N) x)‖ ≤ |Q| * C ^ 2 := (hQ _).trans (mul_le_mul
      (le_abs_self Q) (pow_le_pow_left₀ (norm_nonneg _) (hC (k + N) x) 2) (by positivity)
        (abs_nonneg Q))
    exact (norm_le_add_norm_add _ _).trans (add_le_add ((norm_le_norm_add_norm_sub' _ _).trans
      (add_le_add (hB (mem_range_self x)) h1)) h2)
  -- a subsequence converges in mean, with its derivatives
  obtain ⟨φ, f, hφ, hf, hae⟩ := h.exists_subseq_convergesInMean hγ (fun k => hu (k + N)) hDu
  have hφN : StrictMono fun k => φ k + N := hφ.add_const N
  have hg : ConvergesInMean 2 T.volume
      (fun k x => ∑ i, γ i (F.deriv i (u (φ k + N)) x)) fun x => κ x - q (f x) (f x) := by
    have h3 (k : ℕ) :
        AEStronglyMeasurable (fun x => ∑ i, γ i (F.deriv i (u (φ k + N)) x)) T.volume :=
      (hD (hu (φ k + N))).stronglyMeasurable.aestronglyMeasurable
    have h4 : ∀ᵐ x ∂T.volume, Tendsto (fun k => ∑ i, γ i (F.deriv i (u (φ k + N)) x)) atTop
        (𝓝 (κ x - q (f x) (f x))) := by
      filter_upwards [hae] with x hx
      have h1 := (heq.tendsto_at x).comp hφN.tendsto_atTop
      have h2 := (hqc.tendsto (f x)).comp hx
      exact (h1.sub h2).congr fun k => add_sub_cancel_right _ _
    exact convergesInMean_of_ae_bound (by simp) h3 (fun k x => (hDu (φ k) x).2) h4
  obtain ⟨a, ha⟩ := h.exists_gradient_convergesInMean hγ (fun k => hu (φ k + N)) hf hg
  have hfa : F.IsLocalJet f a := ⟨_, fun k => hu (φ k + N), hf.convergesLocally, fun i =>
    (ha.clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => _) i)).convergesLocally⟩
  have hga : ∀ᵐ x ∂T.volume, κ x - q (f x) (f x) = ∑ i, γ i (a x i) :=
    ae_eq_of_convergesInMean two_ne_zero two_ne_zero hg <| (ha.clm (symbolMap γ)).congr
      (fun k => ae_of_all _ fun x => symbolMap_apply _ _) (ae_of_all _ fun x => symbolMap_apply _ _)
  -- the limit is a smooth solution
  obtain ⟨v, hv, hfv⟩ := hfa.exists_isSmooth T.finrank_eq h hγ (Z := 0) (κ := κ)
    (fun x _ _ => MetricBundle.isSmooth_zero.isSmoothAt x) hq
    (hga.mono fun x hx => by rw [← hx, Pi.zero_apply, zero_apply, add_zero, sub_add_cancel])
    fun m _ => hκ.memLoc (m + 1)
  have hsol (x : M) : ∑ i, γ i (F.deriv i v x) + q (v x) (v x) = κ x :=
    MetricBundle.eqOn_of_ae_eq isOpen_univ
      (fun x _ => ((hD hv).isSmoothAt x).add (hq.isSmoothAt (hv.isSmoothAt x) (hv.isSmoothAt x)))
      (fun x _ => hκ.isSmoothAt x) (by
        filter_upwards [hga, hfv, (hfa.congr hfv (ae_eq_refl a)).ae_eq hv.isLocalJet]
          with x h1 h2 h3 _
        rw [← sub_add_cancel (κ x) (q (f x) (f x)), h1, h3, h2]) (mem_univ x)
  -- the convergence is uniform
  obtain ⟨m, hm⟩ := (isCompact_range hv.continuous_norm).bddAbove
  obtain ⟨m', hm'⟩ := (isCompact_range (hD hv).continuous_norm).bddAbove
  have hw (k : ℕ) : F.IsSmooth fun x => u (φ k + N) x - v x := (hu _).sub hv
  have h4 : ConvergesInMean 4 T.volume (fun k x => u (φ k + N) x - v x) fun _ => 0 := by
    have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    refine convergesInMean_of_ae_bound (by simp)
      (fun k => (hw k).stronglyMeasurable.aestronglyMeasurable)
      (fun k x => (norm_sub_le _ _).trans (add_le_add (hC (φ k + N) x) (hm (mem_range_self x)))) ?_
    filter_upwards [hae, hfv] with x hx hx'
    rw [← sub_self (v x), ← hx']
    exact hx.sub_const _
  refine ⟨fun k => φ k + N, v, hφN, hv, hsol, Metric.tendstoUniformly_iff.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hsup⟩ := h.exists_norm_le_of_eLpNorm_le hγ isCompact_univ isOpen_univ
    (subset_univ _) (B := |B' + m'|) (abs_nonneg _) (half_pos hε)
  have h5 := h4.2.2.eventually_le_const (ENNReal.coe_pos.2 hδ)
  filter_upwards [h5] with k hk x
  rw [dist_eq_norm']
  refine (hsup _ (fun x _ => (hw k).isSmoothAt x) (fun x _ => ?_) ?_ x (mem_univ x)).trans_lt
    (half_lt_self hε)
  · simp only [MetricBundle.deriv_sub ((hu (φ k + N)).isDiffAt x) (hv.isDiffAt x), map_sub,
      Finset.sum_sub_distrib]
    refine (norm_sub_le _ _).trans ((add_le_add (hDu (φ k) x).2 (hm' (mem_range_self x))).trans
      ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) ?_)))
    have := norm_nonneg (u (φ k + N) x - v x)
    nlinarith
  · rw [Measure.restrict_univ]
    exact (congrArg (eLpNorm · 4 T.volume) (sub_zero _)).symm.trans_le hk

end FurtherProofs.InstantonKnot
