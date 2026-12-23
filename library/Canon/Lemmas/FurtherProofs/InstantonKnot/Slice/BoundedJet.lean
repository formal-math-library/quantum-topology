/-
Bounded sections of local class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LocalJet
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.BoundedApprox

/-!
# Bounded sections of local class `L²_1`

Bounded sections of local class `L²_1` are limits of bounded smooth sections.  So the rule of
Leibniz holds for parallel products of such sections, and the chain rule for parallel maps with
bounded derivative.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.smul`: products with smooth functions.
* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.comp`: the chain rule.
* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.exists_approx_bounded`: bounded
  approximation.
* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.pairing`: the rule of Leibniz.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {f : M → V} {g : M → PiLp 2 fun _ : Fin n => V}

omit [FiniteDimensional ℝ V] in
/-- Products with a function which is bounded on a compact set. -/
private theorem convergesInMean_smul {a : M → ℝ} (ha : StronglyMeasurable a) {K : Set M}
    (hK : IsCompact K) {C : ℝ} (hC : ∀ x ∈ K, |a x| ≤ C) {u : ℕ → M → V} {v : M → V}
    (huv : ConvergesInMean 2 (T.volume.restrict K) u v) :
    ConvergesInMean 2 (T.volume.restrict K) (fun k x => a x • u k x) fun x => a x • v x := by
  refine convergesInMean_clm_apply ENNReal.ofNat_ne_top
    (L := fun _ x => a x • ContinuousLinearMap.id ℝ V)
    (fun _ => (ha.smul_const _).aestronglyMeasurable) (C := C)
    (fun _ => (ae_restrict_mem hK.measurableSet).mono fun x hx => ?_) huv
    (ae_of_all _ fun _ => tendsto_const_nhds)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hC x hx)

/-- The products of a convergent sequence of smooth sections with a smooth function. -/
theorem convergesLocally_smul {w : ℕ → M → V} (hw : ∀ k, F.IsSmooth (w k))
    (h1 : ConvergesLocally 2 T.volume w f)
    (h2 : ∀ i, ConvergesLocally 2 T.volume (fun k => F.deriv i (w k)) fun x => g x i) {θ : M → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) :
    ConvergesLocally 2 T.volume (fun k x => θ x • w k x) (fun x => θ x • f x) ∧
      ∀ i, ConvergesLocally 2 T.volume (fun k => F.deriv i fun x => θ x • w k x) fun x =>
        frameDeriv T.frame i θ x • f x + θ x • g x i := by
  have hθ' : (trivial T ℝ).IsSmooth θ := isSmooth_trivial.2 hθ
  have hb : ∀ {K : Set M}, IsCompact K → ∃ C, ∀ x ∈ K, |θ x| ≤ C := fun hK =>
    hK.exists_bound_of_continuousOn hθ.continuous.continuousOn
  have hd : ∀ i, StronglyMeasurable (frameDeriv T.frame i θ) := fun i =>
    (funext fun x => deriv_trivial i θ x : (trivial T ℝ).deriv i θ = frameDeriv T.frame i θ) ▸
      hθ'.stronglyMeasurable_deriv i
  refine ⟨fun K hK => ?_, fun i K hK => ?_⟩
  · obtain ⟨C, hC⟩ := hb hK
    exact convergesInMean_smul hθ.continuous.stronglyMeasurable hK hC (h1 K hK)
  · obtain ⟨C, hC⟩ := hb hK
    obtain ⟨C', hC'⟩ := hθ'.exists_norm_deriv_le hK
    refine ((convergesInMean_smul (hd i) hK (C := C') (fun x hx => ?_) (h1 K hK)).add
      (convergesInMean_smul hθ.continuous.stronglyMeasurable hK hC (h2 i K hK))).congr
        (fun k => ae_of_all _ fun x => ?_) (ae_eq_refl _)
    · rw [← deriv_trivial]
      exact hC' x hx i
    · exact (deriv_smul (hθ.mdifferentiableAt (by simp)) ((hw k).isDiffAt x)).symm

namespace IsLocalJet

/-- **Products with smooth functions.** -/
theorem smul (h : F.IsLocalJet f g) {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) :
    F.IsLocalJet (fun x => θ x • f x) fun x =>
      WithLp.toLp 2 fun i => frameDeriv T.frame i θ x • f x + θ x • g x i := by
  obtain ⟨w, hw, h1, h2⟩ := h
  exact ⟨fun k x => θ x • w k x, fun k => (hw k).smul hθ, convergesLocally_smul hw h1 h2 hθ⟩

omit [FiniteDimensional ℝ V] in
/-- An approximation by smooth sections which converges almost everywhere. -/
theorem exists_approx_ae [SigmaCompactSpace M] (h : F.IsLocalJet f g) :
    ∃ w : ℕ → M → V, (∀ k, F.IsSmooth (w k)) ∧
      (∀ᵐ x ∂T.volume, Tendsto (fun k => w k x) atTop (𝓝 (f x))) ∧
      ConvergesLocally 2 T.volume w f ∧
      ∀ i, ConvergesLocally 2 T.volume (fun k => F.deriv i (w k)) fun x => g x i := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨w, hw, h1, h2⟩ := h
  obtain ⟨φ, hφ, hae⟩ := h1.exists_subseq_ae
  have hsub : ∀ {u : ℕ → M → V} {v : M → V}, ConvergesLocally 2 T.volume u v →
      ConvergesLocally 2 T.volume (fun k => u (φ k)) v := fun h K hK =>
    ⟨fun k => (h K hK).1 (φ k), (h K hK).2.1, (h K hK).2.2.comp hφ.tendsto_atTop⟩
  exact ⟨fun k => w (φ k), fun k => hw (φ k), hae, hsub h1, fun i => hsub (h2 i)⟩

section Comp

variable {Ψ : V → W} (hΨ : IsParallelMap F F' Ψ) (hs : ContDiff ℝ ∞ Ψ)
  {C : ℝ≥0} (hC : ∀ v, ‖fderiv ℝ Ψ v‖ ≤ C)
include hΨ hs hC

omit [T2Space M] [FiniteDimensional ℝ W] in
/-- The derivatives of the images of a sequence of smooth sections which converges. -/
private theorem convergesLocally_deriv_comp {w : ℕ → M → V} (hw : ∀ k, F.IsSmooth (w k))
    (hae : ∀ᵐ x ∂T.volume, Tendsto (fun k => w k x) atTop (𝓝 (f x))) {i : Fin n} {a : M → V}
    (h : ConvergesLocally 2 T.volume (fun k => F.deriv i (w k)) a) :
    ConvergesLocally 2 T.volume (fun k => F'.deriv i fun x => Ψ (w k x)) fun x =>
      fderiv ℝ Ψ (f x) (a x) := fun K hK => by
  have hD : Continuous (fderiv ℝ Ψ) := hs.continuous_fderiv (by simp)
  refine (convergesInMean_clm_apply (p := 2) ENNReal.ofNat_ne_top
    (L := fun k x => fderiv ℝ Ψ (w k x))
    (fun k => (hD.comp_stronglyMeasurable (hw k).stronglyMeasurable).aestronglyMeasurable)
    (fun k => ae_of_all _ fun x => hC _) (h K hK) ?_).congr
      (fun k => ae_of_all _ fun x => (hΨ.deriv ((hw k).isDiffAt x) i).symm) (ae_eq_refl _)
  filter_upwards [ae_restrict_of_ae hae] with x hx
  exact ((ContinuousLinearMap.apply ℝ W (a x)).continuous.tendsto _).comp ((hD.tendsto _).comp hx)

omit [FiniteDimensional ℝ V] in
/-- The images of a sequence of smooth sections which converges. -/
private theorem convergesLocally_comp [BoundarylessManifold I M] {w : ℕ → M → V}
    (hw : ∀ k, F.IsSmooth (w k)) (h : ConvergesLocally 2 T.volume w f) :
    ConvergesLocally 2 T.volume (fun k x => Ψ (w k x)) fun x => Ψ (f x) := fun K hK => by
  have hL : LipschitzWith C Ψ := lipschitzWith_of_nnnorm_fderiv_le
    (hs.differentiable (by simp)) fun v => NNReal.coe_le_coe.1 (hC v)
  obtain ⟨h1, h2, h3⟩ := h K hK
  have hd : ∀ k, eLpNorm ((fun x => Ψ (w k x)) - fun x => Ψ (f x)) 2 (T.volume.restrict K) ≤
      C * eLpNorm (w k - f) 2 (T.volume.restrict K) := fun k =>
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x =>
      NNReal.coe_le_coe.1 (by simpa using hL.norm_sub_le (w k x) (f x))) 2
  have hm : ∀ k, MemLp (fun x => Ψ (w k x)) 2 (T.volume.restrict K) := fun k =>
    (hΨ.isSmooth hs (hw k)).memLp_restrict 2 hK
  refine ⟨hm, ?_, SobolevEmbedding.tendsto_zero_of_le_mul hd h3⟩
  have h4 := (hm 0).sub (⟨(hm 0).1.sub (hs.continuous.comp_aestronglyMeasurable h2.1),
    (hd 0).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ((h1 0).sub h2).2)⟩ :
      MemLp ((fun x => Ψ (w 0 x)) - fun x => Ψ (f x)) 2 _)
  simpa using h4

/-- **The chain rule** for parallel maps with bounded derivative. -/
theorem comp [BoundarylessManifold I M] [SigmaCompactSpace M] (h : F.IsLocalJet f g) :
    F'.IsLocalJet (fun x => Ψ (f x)) fun x =>
      WithLp.toLp 2 fun i => fderiv ℝ Ψ (f x) (g x i) := by
  obtain ⟨w, hw, hae, h1, h2⟩ := h.exists_approx_ae
  exact ⟨fun k x => Ψ (w k x), fun k => hΨ.isSmooth hs (hw k),
    convergesLocally_comp hΨ hs hC hw h1, fun i =>
      convergesLocally_deriv_comp hΨ hs hC hw hae (h2 i)⟩

end Comp

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **Bounded sections are limits of bounded smooth sections.** -/
theorem exists_approx_bounded (h : F.IsLocalJet f g) {C : ℝ} (hC : 0 < C) (hf : ∀ x, ‖f x‖ ≤ C) :
    ∃ w : ℕ → M → V, (∀ k, F.IsSmooth (w k)) ∧ (∀ k x, ‖w k x‖ ≤ 2 * C) ∧
      (∀ᵐ x ∂T.volume, Tendsto (fun k => w k x) atTop (𝓝 (f x))) ∧
      ConvergesLocally 2 T.volume w f ∧
      ∀ i, ConvergesLocally 2 T.volume (fun k => F.deriv i (w k)) fun x => g x i := by
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (4 - s / C ^ 2)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))
  set Ψ : V → V := fun v => χ (‖v‖ ^ 2) • v with hΨdef
  have hΨ : IsParallelMap F F Ψ := F.isParallelMap_radial (hχ.differentiable (by simp))
  have hs : ContDiff ℝ ∞ Ψ := (hχ.comp (contDiff_norm_sq ℝ)).smul contDiff_id
  have h0 : ∀ v, 2 * C < ‖v‖ → Ψ v = 0 := fun v hv => by
    have h1 : χ (‖v‖ ^ 2) = 0 := Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      nlinarith)
    rw [hΨdef]
    simp only [h1, zero_smul]
  have h2 : ∀ v, ‖Ψ v‖ ≤ 2 * C := fun v => by
    by_cases hv : 2 * C < ‖v‖
    · rw [h0 v hv, norm_zero]
      positivity
    · rw [hΨdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
        (not_lt.1 hv)
  have h3 : ∀ v, ‖v‖ ≤ C → Ψ =ᶠ[𝓝 v] id := fun v hv => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖v‖ < 3 / 2 * C by linarith)] with y hy
    have h4 : χ (‖y‖ ^ 2) = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_sub_comm, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg y, show ‖y‖ < 3 / 2 * C from hy])
    rw [hΨdef]
    simp only [h4, one_smul, id]
  have hc : HasCompactSupport Ψ := .intro (isCompact_closedBall (0 : V) (2 * C)) fun v hv =>
    h0 v (by simpa using hv)
  obtain ⟨B, hB⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hs.continuous_fderiv (by simp))
  have hB' : ∀ v, ‖fderiv ℝ Ψ v‖ ≤ B.toNNReal := fun v => (hB v).trans (Real.le_coe_toNNReal B)
  have hf1 : ∀ x, Ψ (f x) = f x := fun x => (h3 _ (hf x)).self_of_nhds
  have hf2 : ∀ x, fderiv ℝ Ψ (f x) = ContinuousLinearMap.id ℝ V := fun x => by
    rw [(h3 _ (hf x)).fderiv_eq, fderiv_id]
  obtain ⟨w, hw, hae, h4, h5⟩ := h.exists_approx_ae
  refine ⟨fun k x => Ψ (w k x), fun k => hΨ.isSmooth hs (hw k), fun k x => h2 _, ?_, ?_,
    fun i => ?_⟩
  · filter_upwards [hae] with x hx
    simpa [hf1, Function.comp_def] using (hs.continuous.tendsto _).comp hx
  · simpa [hf1] using convergesLocally_comp hΨ hs hB' hw h4
  · simpa [hf2] using convergesLocally_deriv_comp hΨ hs hB' hw hae (h5 i)

variable {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
  {F'' : MetricBundle T W'} {B : V →ₗ[ℝ] W →ₗ[ℝ] W'} {f' : M → W}
  {g' : M → PiLp 2 fun _ : Fin n => W}

/-- **The rule of Leibniz** for parallel products of bounded sections. -/
theorem pairing (hB : IsParallelPairing F F' F'' B) (h : F.IsLocalJet f g)
    (h' : F'.IsLocalJet f' g') {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) (hf' : ∀ x, ‖f' x‖ ≤ C) :
    F''.IsLocalJet (fun x => B (f x) (f' x)) fun x =>
      WithLp.toLp 2 fun i => B (g x i) (f' x) + B (f x) (g' x i) := by
  have hR : 0 < max C 1 := lt_max_of_lt_right one_pos
  obtain ⟨w, hw, hwR, hae, h1, h2⟩ :=
    h.exists_approx_bounded hR fun x => (hf x).trans (le_max_left _ _)
  obtain ⟨w', hw', hwR', hae', h1', h2'⟩ :=
    h'.exists_approx_bounded hR fun x => (hf' x).trans (le_max_left _ _)
  have hleft : ∀ {K : Set M} {u : ℕ → M → W} {v : M → W},
      ConvergesInMean 2 (T.volume.restrict K) u v →
      ConvergesInMean 2 (T.volume.restrict K) (fun k x => B (w k x) (u k x)) fun x =>
        B (f x) (v x) := fun {K u v} hu => by
    refine convergesInMean_clm_apply (p := 2) ENNReal.ofNat_ne_top
      (L := fun k x => B.toContinuousBilinearMap (w k x)) (C := ‖B.toContinuousBilinearMap‖ *
        (2 * max C 1)) (fun k => (B.toContinuousBilinearMap.continuous.comp_stronglyMeasurable
          (hw k).stronglyMeasurable).aestronglyMeasurable)
      (fun k => ae_of_all _ fun x => (B.toContinuousBilinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hwR k x) (norm_nonneg _))) hu ?_
    filter_upwards [ae_restrict_of_ae hae] with x hx
    exact ((B.toContinuousBilinearMap.flip (v x)).continuous.tendsto _).comp hx
  have hright : ∀ {K : Set M} {u : ℕ → M → V} {v : M → V},
      ConvergesInMean 2 (T.volume.restrict K) u v →
      ConvergesInMean 2 (T.volume.restrict K) (fun k x => B (u k x) (w' k x)) fun x =>
        B (v x) (f' x) := fun {K u v} hu => by
    refine convergesInMean_clm_apply (p := 2) ENNReal.ofNat_ne_top
      (L := fun k x => B.toContinuousBilinearMap.flip (w' k x))
      (C := ‖B.toContinuousBilinearMap.flip‖ * (2 * max C 1))
      (fun k => (B.toContinuousBilinearMap.flip.continuous.comp_stronglyMeasurable
          (hw' k).stronglyMeasurable).aestronglyMeasurable)
      (fun k => ae_of_all _ fun x => (B.toContinuousBilinearMap.flip.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hwR' k x) (norm_nonneg _))) hu ?_
    filter_upwards [ae_restrict_of_ae hae'] with x hx
    exact ((B.toContinuousBilinearMap (v x)).continuous.tendsto _).comp hx
  refine ⟨fun k x => B (w k x) (w' k x), fun k => hB.isSmooth (hw k) (hw' k), fun K hK =>
    hleft (h1' K hK), fun i K hK => ?_⟩
  exact ((hright (h2 i K hK)).add (hleft (h2' i K hK))).congr (fun k => ae_of_all _ fun x =>
    (hB.deriv ((hw k).isDiffAt x) ((hw' k).isDiffAt x) i).symm) (ae_eq_refl _)

end IsLocalJet

end FurtherProofs.InstantonKnot.MetricBundle
