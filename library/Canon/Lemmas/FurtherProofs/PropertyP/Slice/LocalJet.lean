/-
Functions of class `L²_1` on the compact sets of a framed manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Jets

/-!
# Functions of local class `L²_1`

A function on a framed manifold which is square integrable on compact sets together with weak
derivatives along the frame.  The rules of calculus hold: products with the rule of Leibniz, and
compositions with maps which have a continuous and bounded derivative.

## Main definition

* `FurtherProofs.PropertyP.IsLocalJet he f g`: `f` is of local class `L²_1` with weak
  derivatives `g i`.

## Main results

* `FurtherProofs.PropertyP.IsLocalJet.exists_approx`: approximation by smooth functions on a
  compact set.
* `FurtherProofs.PropertyP.IsLocalJet.isWeakFrameDeriv_bilin`: the rule of Leibniz.
* `FurtherProofs.PropertyP.IsLocalJet.comp`: the chain rule.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Mean

variable {X V V' W : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ν : Measure X}

omit [NormedSpace ℝ V] in
/-- A function which is measurable on compact sets is measurable. -/
theorem aestronglyMeasurable_of_restrict [TopologicalSpace X] [SigmaCompactSpace X] {f : X → V}
    (h : ∀ K : Set X, IsCompact K → AEStronglyMeasurable f (ν.restrict K)) :
    AEStronglyMeasurable f ν := by
  rw [← Measure.restrict_univ (μ := ν), ← iUnion_compactCovering X]
  exact aestronglyMeasurable_iUnion_iff.2 fun n => h _ (isCompact_compactCovering X n)

/-- A bilinear map carries two sequences converging in `L²` to one converging in `L¹`. -/
theorem convergesInMean_one_bilin (B : V →L[ℝ] V' →L[ℝ] W) {F : ℕ → X → V} {f : X → V}
    {G : ℕ → X → V'} {g : X → V'} (hF : ConvergesInMean 2 ν F f) (hG : ConvergesInMean 2 ν G g) :
    ConvergesInMean 1 ν (fun n x => B (F n x) (G n x)) fun x => B (f x) (g x) := by
  have hle : ∀ {a : X → V} {b : X → V'}, MemLp a 2 ν → MemLp b 2 ν →
      eLpNorm (fun x => B (a x) (b x)) 1 ν ≤ ‖B‖₊ * eLpNorm a 2 ν * eLpNorm b 2 ν := fun ha hb =>
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm ha.1 hb.1 (fun v w => B v w) ‖B‖₊
      (ae_of_all _ fun x => NNReal.coe_le_coe.1 (by simpa using B.le_opNorm₂ (_ : V) (_ : V')))
  have hmem : ∀ {a : X → V} {b : X → V'}, MemLp a 2 ν → MemLp b 2 ν →
      MemLp (fun x => B (a x) (b x)) 1 ν := fun ha hb =>
    ⟨B.aestronglyMeasurable_comp₂ ha.1 hb.1, (hle ha hb).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ha.eLpNorm_lt_top) hb.eLpNorm_lt_top)⟩
  refine ⟨fun n => hmem (hF.1 n) (hG.1 n), hmem hF.2.1 hG.2.1, ?_⟩
  have hlim : Tendsto (fun n => (‖B‖₊ : ℝ≥0∞) * eLpNorm (F n - f) 2 ν *
        (eLpNorm (G n - g) 2 ν + eLpNorm g 2 ν)
      + ‖B‖₊ * eLpNorm f 2 ν * eLpNorm (G n - g) 2 ν) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (‖B‖₊ : ℝ≥0∞) * eLpNorm (F n - f) 2 ν) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hF.2.2 (Or.inr (ENNReal.coe_ne_top (r := ‖B‖₊)))
    have h2 : Tendsto (fun n => eLpNorm (G n - g) 2 ν + eLpNorm g 2 ν) atTop
        (𝓝 (eLpNorm g 2 ν)) := by simpa using hG.2.2.add_const (eLpNorm g 2 ν)
    have h3 : Tendsto (fun n => (‖B‖₊ : ℝ≥0∞) * eLpNorm f 2 ν * eLpNorm (G n - g) 2 ν) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hG.2.2
        (Or.inr (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := ‖B‖₊)) hF.2.1.eLpNorm_ne_top))
    simpa using (ENNReal.Tendsto.mul h1 (Or.inr hG.2.1.eLpNorm_ne_top) h2
      (Or.inr ENNReal.zero_ne_top)).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => ?_
  have heq : ((fun x => B (F n x) (G n x)) - fun x => B (f x) (g x)) =
      (fun x => B ((F n - f) x) (G n x)) + fun x => B (f x) ((G n - g) x) := by
    funext x
    simp
  simp only [heq]
  refine (eLpNorm_add_le (hmem ((hF.1 n).sub hF.2.1) (hG.1 n)).1
    (hmem hF.2.1 ((hG.1 n).sub hG.2.1)).1 le_rfl).trans (add_le_add ?_ ?_)
  · refine (hle ((hF.1 n).sub hF.2.1) (hG.1 n)).trans (mul_le_mul' le_rfl ?_)
    have h := eLpNorm_add_le (p := 2) ((hG.1 n).sub hG.2.1).1 hG.2.1.1 (by norm_num)
    simpa only [sub_add_cancel] using h
  · exact hle hF.2.1 ((hG.1 n).sub hG.2.1)

end Mean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The sequence converges to `f` in the mean of order `p` on every compact set. -/
def ConvergesLocally (p : ℝ≥0∞) (μ : Measure M) (F : ℕ → M → V) (f : M → V) : Prop :=
  ∀ K : Set M, IsCompact K → ConvergesInMean p (μ.restrict K) F f

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ChartedSpace H M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Convergence in the mean on the whole space. -/
theorem _root_.Manifold.ConvergesInMean.convergesLocally {p : ℝ≥0∞} {μ : Measure M}
    {F : ℕ → M → V} {f : M → V} (h : ConvergesInMean p μ F f) : ConvergesLocally p μ F f :=
  fun K _ => ⟨fun n => (h.1 n).restrict K, h.2.1.restrict K,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2 (fun _ => zero_le)
      fun _ => eLpNorm_mono_measure _ Measure.restrict_le_self⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Integrals against continuous fields of linear maps with compact support converge. -/
theorem ConvergesLocally.tendsto_integral [T2Space M] {μ : Measure M} {F : ℕ → M → V} {f : M → V}
    (h : ConvergesLocally 1 μ F f) {L : M → V →L[ℝ] W} (hL : Continuous L)
    (hc : HasCompactSupport L) :
    Integrable (fun x => L x (f x)) μ ∧ (∀ n, Integrable (fun x => L x (F n x)) μ) ∧
      Tendsto (fun n => ∫ x, L x (F n x) ∂μ) atTop (𝓝 (∫ x, L x (f x) ∂μ)) := by
  obtain ⟨h1, h2, h3⟩ := h _ hc.isCompact
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hL
  have h0 : ∀ x ∉ tsupport L, L x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hint : ∀ {q : M → V}, MemLp q 1 (μ.restrict (tsupport L)) →
      IntegrableOn (fun x => L x (q x)) (tsupport L) μ := fun {q} hq => memLp_one_iff_integrable.1
    (hq.of_le_mul (c := C) ((ContinuousLinearMap.apply ℝ W : V →L[ℝ] (V →L[ℝ] W) →L[ℝ] W).flip
      |>.aestronglyMeasurable_comp₂
        (hL.stronglyMeasurable_of_hasCompactSupport hc).aestronglyMeasurable hq.1)
      (ae_of_all _ fun x => ((L x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))))
  have hon : ∀ {q : M → V}, IntegrableOn (fun x => L x (q x)) (tsupport L) μ →
      Integrable (fun x => L x (q x)) μ := fun {q} hq =>
    (integrableOn_iff_integrable_of_support_subset fun x hx => by_contra fun h =>
      hx (by rw [h0 x h, _root_.zero_apply])).1 hq
  have heq : ∀ q : M → V, ∫ x, L x (q x) ∂μ = ∫ x in tsupport L, L x (q x) ∂μ := fun q =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [h0 x hx, _root_.zero_apply]).symm
  refine ⟨hon (hint h2), fun n => hon (hint (h1 n)), ?_⟩
  rw [heq]
  simp only [heq]
  refine tendsto_integral_of_L1' _ (hint h2).1 (Eventually.of_forall fun n => hint (h1 n))
    (SobolevEmbedding.tendsto_zero_of_le_mul (C := C.toNNReal) (fun n =>
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := F n - f) (ae_of_all _ fun x => ?_) 1) h3)
  refine NNReal.coe_le_coe.1 ?_
  simp only [Pi.sub_apply, ← map_sub, NNReal.coe_mul, coe_nnnorm]
  exact ((L x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC x).trans (Real.le_coe_toNNReal C)) (norm_nonneg _))

/-- Weak derivatives pass to limits in the mean on compact sets. -/
theorem isWeakFrameDeriv_of_convergesLocally [T2Space M] {i : ι} {F G : ℕ → M → V} {f g : M → V}
    (h : ∀ n, IsWeakFrameDeriv he i (F n) (G n)) (hF : ConvergesLocally 1 (frameVolume e) F f)
    (hG : ConvergesLocally 1 (frameVolume e) G g) : IsWeakFrameDeriv he i f g := by
  intro w hw hc
  have hD : Continuous fun x => frameDeriv e i w x + frameDivergence he i x * w x :=
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hw
      (by simp)).add ((continuous_frameDivergence he i).mul hw.continuous)
  have hDc : HasCompactSupport fun x => frameDeriv e i w x + frameDivergence he i x * w x :=
    (hasCompactSupport_frameDeriv e i hc).add hc.mul_left
  have key : ∀ {a : M → ℝ}, Continuous a → HasCompactSupport a →
      Continuous (fun x => a x • ContinuousLinearMap.id ℝ V) ∧
        HasCompactSupport fun x => a x • ContinuousLinearMap.id ℝ V := fun ha hac =>
    ⟨ha.smul continuous_const, hac.smul_right⟩
  obtain ⟨h1, -, h2⟩ := hG.tendsto_integral (key hw.continuous hc).1 (key hw.continuous hc).2
  obtain ⟨h3, -, h4⟩ := hF.tendsto_integral (key hD hDc).1 (key hD hDc).2
  exact ⟨h1, h3, tendsto_nhds_unique h2 (h4.neg.congr fun n => (h n w hw hc).2.2.symm)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ChartedSpace H M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Convergence in the mean of order two gives convergence in the mean on compact sets. -/
theorem ConvergesLocally.of_two {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {F : ℕ → M → V}
    {f : M → V} (h : ConvergesLocally 2 μ F f) : ConvergesLocally 1 μ F f := fun K hK => by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨h1, h2, h3⟩ := h K hK
  refine ⟨fun n => (h1 n).mono_exponent one_le_two, h2.mono_exponent one_le_two, ?_⟩
  have hlim : Tendsto (fun n => eLpNorm (F n - f) 2 (μ.restrict K) *
      μ.restrict K univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) atTop (𝓝 0) := by
    have h4 : μ.restrict K univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top (μ.restrict K) univ)
    have h5 := ENNReal.Tendsto.mul_const h3 (Or.inr h4)
    rwa [zero_mul] at h5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two ((h1 n).sub h2).1

/-- The function `f` is of class `L²_1` on compact sets, with weak derivatives `g i` along the
frame. -/
structure IsLocalJet (he : IsLocalFrameOn I E ∞ e univ) (f : M → V) (g : ι → M → V) : Prop where
  memLp (K : Set M) : IsCompact K → MemLp f 2 ((frameVolume e).restrict K)
  memLp_deriv (i : ι) (K : Set M) : IsCompact K → MemLp (g i) 2 ((frameVolume e).restrict K)
  isWeakFrameDeriv (i : ι) : IsWeakFrameDeriv he i f (g i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [FiniteDimensional ℝ V] in
/-- A function which is square integrable on compact sets, cut off. -/
theorem memLp_smul_of_restrict {μ : Measure M} {f : M → V}
    (hf : ∀ K : Set M, IsCompact K → MemLp f 2 (μ.restrict K)) {θ : M → ℝ} (hθ : Continuous θ)
    (hθc : HasCompactSupport θ) : MemLp (fun x => θ x • f x) 2 μ := by
  have h : (fun x => θ x • f x) = (tsupport θ).indicator fun x => θ x • f x := by
    refine (indicator_eq_self.2 fun x hx => ?_).symm
    exact subset_tsupport _ fun h0 => hx (by simp [h0])
  rw [h, memLp_indicator_iff_restrict (isClosed_tsupport θ).measurableSet]
  obtain ⟨C, hC⟩ := hθc.exists_bound_of_continuous hθ
  refine (hf _ hθc.isCompact).of_le_mul (c := C)
    (hθ.aestronglyMeasurable.smul (hf _ hθc.isCompact).1) (ae_of_all _ fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

namespace IsLocalJet

variable {f : M → V} {g : ι → M → V} (h : IsLocalJet he f g)

include h

/-- A function which is square integrable on compact sets is locally integrable. -/
theorem locallyIntegrable : LocallyIntegrable f (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  refine locallyIntegrable_iff.2 fun K hK => ?_
  have : IsFiniteMeasure ((frameVolume e).restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (h.memLp K hK).integrable one_le_two

variable [T2Space M]

/-- The cut-off of a function of local class `L²_1`. -/
theorem cut {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθc : HasCompactSupport θ) :
    MemLp (fun x => θ x • f x) 2 (frameVolume e) ∧
      (∀ i, MemLp (fun x => θ x • g i x + frameDeriv e i θ x • f x) 2 (frameVolume e)) ∧
      ∀ i, IsWeakFrameDeriv he i (fun x => θ x • f x)
        fun x => θ x • g i x + frameDeriv e i θ x • f x := by
  have hd : ∀ i, Continuous (frameDeriv e i θ) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hθ (by simp)
  exact ⟨memLp_smul_of_restrict h.memLp hθ.continuous hθc, fun i =>
    (memLp_smul_of_restrict (h.memLp_deriv i) hθ.continuous hθc).add
      (memLp_smul_of_restrict h.memLp (hd i) (hasCompactSupport_frameDeriv e i hθc)),
    fun i => (h.isWeakFrameDeriv i).smul_left hθ (hd i) h.locallyIntegrable⟩

variable [SigmaCompactSpace M]

/-- **Approximation by smooth functions**, in the mean on compact sets together with the
derivatives. -/
theorem exists_approx : ∃ w : ℕ → M → V, (∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (w n)) ∧
    ConvergesLocally 2 (frameVolume e) w f ∧
    ∀ i, ConvergesLocally 2 (frameVolume e) (fun n => frameDeriv e i (w n)) (g i) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  set μ := frameVolume e
  let K : CompactExhaustion M := default
  have hstep : ∀ n : ℕ, ∃ w : M → V, ContMDiff I 𝓘(ℝ, V) ∞ w ∧
      eLpNorm (w - f) 2 (μ.restrict (K n)) ≤ (n + 1 : ℝ≥0∞)⁻¹ ∧
      ∀ i, eLpNorm (frameDeriv e i w - g i) 2 (μ.restrict (K n)) ≤ (n + 1 : ℝ≥0∞)⁻¹ := by
    intro n
    obtain ⟨θ, hθ1, hθ0, hθI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
      (n := (⊤ : ℕ∞)) (K.isCompact n).isClosed (K.subset_interior_succ n)
    have hθc : HasCompactSupport θ := HasCompactSupport.intro (K.isCompact (n + 1)) hθ0
    obtain ⟨h1, h2, h3⟩ := h.cut θ.contMDiff hθc
    obtain ⟨v, hv, -, hv1, hv2⟩ := SobolevEmbedding.exists_seq_contMDiff_tendsto_of_compact he
      hθc.isCompact h1 h2 h3 (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])
      (fun i x hx => by rw [image_eq_zero_of_notMem_tsupport hx,
        frameDeriv_eq_zero_of_notMem_tsupport e i hx, zero_smul, zero_smul, add_zero])
    have hpos : (0 : ℝ≥0∞) < (n + 1 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (by simp)
    obtain ⟨m, hm1, hm2⟩ := ((hv1.eventually (ge_mem_nhds hpos)).and
      (eventually_all.2 fun i => (hv2 i).eventually (ge_mem_nhds hpos))).exists
    have hK1 : ∀ x ∈ K n, θ x = 1 ∧ ∀ i, frameDeriv e i θ x = 0 := fun x hx => by
      have h4 : (θ : M → ℝ) =ᶠ[𝓝 x] fun _ => 1 := hθ1.filter_mono (nhds_le_nhdsSet hx)
      refine ⟨h4.self_of_nhds, fun i => ?_⟩
      unfold frameDeriv
      rw [h4.mfderiv_eq, mfderiv_const]
      rfl
    have hle : ∀ {a b c : M → V}, (∀ x ∈ K n, b x = c x) → eLpNorm (a - b) 2 μ ≤
        (n + 1 : ℝ≥0∞)⁻¹ → eLpNorm (a - c) 2 (μ.restrict (K n)) ≤ (n + 1 : ℝ≥0∞)⁻¹ :=
      fun {a b c} hbc hab => by
        refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
          ((eLpNorm_mono_measure (a - b) Measure.restrict_le_self).trans hab)
        filter_upwards [ae_restrict_mem (K.isCompact n).measurableSet] with x hx
        rw [Pi.sub_apply, Pi.sub_apply, hbc x hx]
    refine ⟨v m, hv m, hle (fun x hx => ?_) hm1, fun i => hle (fun x hx => ?_) (hm2 i)⟩
    · rw [(hK1 x hx).1, one_smul]
    · rw [(hK1 x hx).1, (hK1 x hx).2 i, one_smul, zero_smul, add_zero]
  choose w hw hw1 hw2 using hstep
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℝ≥0∞))⁻¹) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun n => ?_
    simp
  have key : ∀ {a : ℕ → M → V} {b : M → V}, (∀ n, Continuous (a n)) →
      (∀ L : Set M, IsCompact L → MemLp b 2 (μ.restrict L)) →
      (∀ n : ℕ, eLpNorm (a n - b) 2 (μ.restrict (K n)) ≤ (n + 1 : ℝ≥0∞)⁻¹) →
      ConvergesLocally 2 μ a b := fun {a b} ha hb hab L hL => by
    have : IsFiniteMeasure (μ.restrict L) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hL.measure_lt_top⟩
    refine ⟨fun n => ?_, hb L hL, ?_⟩
    · obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn (ha n).continuousOn
      exact MemLp.of_bound (ha n).aestronglyMeasurable C
        ((ae_restrict_mem hL.measurableSet).mono hC)
    · obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact hL
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono (hN.trans (K.subset hn)) le_rfl)).trans
        (hab n)
  exact ⟨w, hw, key (fun n => (hw n).continuous) h.memLp hw1, fun i =>
    key (fun n => continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
      (hw n) (by simp)) (h.memLp_deriv i) fun n => hw2 n i⟩

/-- **The rule of Leibniz** for a bilinear expression. -/
theorem isWeakFrameDeriv_bilin (B : V →L[ℝ] V' →L[ℝ] W) {f' : M → V'} {g' : ι → M → V'}
    (h' : IsLocalJet he f' g') (i : ι) : IsWeakFrameDeriv he i (fun x => B (f x) (f' x))
      fun x => B (g i x) (f' x) + B (f x) (g' i x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨v, hv, hv1, hv2⟩ := h.exists_approx
  obtain ⟨v', hv', hv1', hv2'⟩ := h'.exists_approx
  refine isWeakFrameDeriv_of_convergesLocally (F := fun n x => B (v n x) (v' n x))
    (G := fun n x => B (frameDeriv e i (v n) x) (v' n x) + B (v n x) (frameDeriv e i (v' n) x))
    (fun n => ?_) (fun K hK => convergesInMean_one_bilin B (hv1 K hK) (hv1' K hK)) fun K hK =>
      (convergesInMean_one_bilin B (hv2 i K hK) (hv1' K hK)).add
        (convergesInMean_one_bilin B (hv1 K hK) (hv2' i K hK))
  have h1 := isWeakFrameDeriv_frameDeriv he i
    ((contMDiff_bilin B (hv n) (hv' n)).of_le (by simp))
  refine h1.congr (ae_eq_refl _) (ae_of_all _ fun x => ?_)
  exact frameDeriv_fun_bilin e i B ((hv n).mdifferentiableAt (by simp))
    ((hv' n).mdifferentiableAt (by simp))

/-- **The chain rule** for a map with continuous and bounded derivative. -/
theorem comp {Ψ : V → W} (hΨ : ContDiff ℝ 1 Ψ) {C : ℝ≥0} (hC : ∀ v, ‖fderiv ℝ Ψ v‖ ≤ C) :
    IsLocalJet he (fun x => Ψ (f x)) fun i x => fderiv ℝ Ψ (f x) (g i x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := frameVolume e
  have hD : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv one_ne_zero
  have hL : LipschitzWith C Ψ := lipschitzWith_of_nnnorm_fderiv_le
    (hΨ.differentiable one_ne_zero) fun v => NNReal.coe_le_coe.1 (hC v)
  have happ : ∀ {ν : Measure M} {a b : M → V}, AEStronglyMeasurable a ν → AEStronglyMeasurable b ν →
      AEStronglyMeasurable (fun x => fderiv ℝ Ψ (a x) (b x)) ν := fun ha hb =>
    (ContinuousLinearMap.apply ℝ W : V →L[ℝ] (V →L[ℝ] W) →L[ℝ] W).flip.aestronglyMeasurable_comp₂
      (hD.comp_aestronglyMeasurable ha) hb
  have hmem : ∀ {ν : Measure M} {a b : M → V}, AEStronglyMeasurable a ν → MemLp b 2 ν →
      MemLp (fun x => fderiv ℝ Ψ (a x) (b x)) 2 ν := fun ha hb =>
    hb.of_le_mul (c := C) (happ ha hb.1) (ae_of_all _ fun x =>
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)))
  have hmem0 : ∀ {ν : Measure M} [IsFiniteMeasure ν] {a : M → V}, MemLp a 2 ν →
      MemLp (fun x => Ψ (a x)) 2 ν := fun {ν _ a} ha => by
    refine ((memLp_const ‖Ψ 0‖).add (ha.norm.const_mul (C : ℝ))).of_le
      (hΨ.continuous.comp_aestronglyMeasurable ha.1) (ae_of_all _ fun x => ?_)
    have h1 := hL.norm_sub_le (a x) 0
    rw [sub_zero] at h1
    refine le_trans ?_ (le_abs_self _)
    have h2 := norm_sub_norm_le (Ψ (a x)) (Ψ 0)
    simp only [Pi.add_apply]
    linarith
  refine ⟨fun K hK => ?_, fun i K hK => hmem (h.memLp K hK).1 (h.memLp_deriv i K hK), fun i => ?_⟩
  · have : IsFiniteMeasure (μ.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact hmem0 (h.memLp K hK)
  obtain ⟨v, hv, hv1, hv2⟩ := h.exists_approx
  refine isWeakFrameDeriv_of_convergesLocally (F := fun n x => Ψ (v n x))
    (G := fun n x => fderiv ℝ Ψ (v n x) (frameDeriv e i (v n) x)) (fun n => ?_) ?_ ?_
  · refine (isWeakFrameDeriv_frameDeriv he i
      (hΨ.contMDiff.comp ((hv n).of_le (by simp)))).congr (ae_eq_refl _) (ae_of_all _ fun x => ?_)
    have h1 := (hasMFDerivAt_iff_hasFDerivAt.2
      (hΨ.differentiable one_ne_zero (v n x)).hasFDerivAt).comp x
        ((hv n).mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    exact congrArg (fun L : TangentSpace I x →L[ℝ] W => L (e i x)) h1.mfderiv
  · refine ConvergesLocally.of_two fun K hK => ?_
    have : IsFiniteMeasure (μ.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    obtain ⟨h1, h2, h3⟩ := hv1 K hK
    refine ⟨fun n => hmem0 (h1 n), hmem0 h2, SobolevEmbedding.tendsto_zero_of_le_mul (C := C)
      (fun n => eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := v n - f) (c := C)
        (ae_of_all _ fun x => ?_) 2) h3⟩
    exact NNReal.coe_le_coe.1 (by simpa using hL.norm_sub_le (v n x) (f x))
  · intro K hK
    have : IsFiniteMeasure (μ.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    set ν := μ.restrict K
    obtain ⟨h1, h2, h3⟩ := hv1 K hK
    obtain ⟨h4, h5, h6⟩ := (hv2 i).of_two K hK
    have h5' := h.memLp_deriv i K hK
    refine ⟨fun n => (hmem (h1 n).1 (hv2 i K hK |>.1 n)).mono_exponent one_le_two,
      (hmem h2.1 h5').mono_exponent one_le_two, ?_⟩
    have hzero : Tendsto (fun n => eLpNorm
        (fun x => fderiv ℝ Ψ (v n x) (g i x) - fderiv ℝ Ψ (f x) (g i x)) 1 ν) atTop (𝓝 0) := by
      refine tendsto_of_subseq_tendsto fun ns hns => ?_
      obtain ⟨ms, -, hms⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
        (fun n => (h1 (ns n)).1) h2.1 (h3.comp hns)).exists_seq_tendsto_ae
      refine ⟨ms, ?_⟩
      simp only [eLpNorm_one_eq_lintegral_enorm]
      rw [← lintegral_zero (μ := ν)]
      refine tendsto_lintegral_of_dominated_convergence' (fun x => (2 * C : ℝ≥0) * ‖g i x‖ₑ)
        (fun n => ((happ (h1 _).1 h5'.1).sub (happ h2.1 h5'.1)).enorm)
        (fun n => ae_of_all _ fun x => ?_) ?_ ?_
      · have h7 : ‖fderiv ℝ Ψ (v (ns (ms n)) x) (g i x) - fderiv ℝ Ψ (f x) (g i x)‖ ≤
            2 * C * ‖g i x‖ := by
          refine (norm_sub_le _ _).trans ?_
          have h8 : ∀ y, ‖fderiv ℝ Ψ y (g i x)‖ ≤ C * ‖g i x‖ := fun y =>
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _))
          linarith [h8 (v (ns (ms n)) x), h8 (f x)]
        simp only [enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
        exact NNReal.coe_le_coe.1 (by simpa using h7)
      · rw [lintegral_const_mul'' _ h5.1.enorm]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top
          (by simpa [eLpNorm_one_eq_lintegral_enorm] using h5.eLpNorm_ne_top)
      · filter_upwards [hms] with x hx
        have h7 : Tendsto (fun n => fderiv ℝ Ψ (v (ns (ms n)) x) (g i x) -
            fderiv ℝ Ψ (f x) (g i x)) atTop (𝓝 0) := by
          have h8 := ((ContinuousLinearMap.apply ℝ W (g i x)).continuous.tendsto _).comp
            ((hD.tendsto (f x)).comp hx)
          simpa using h8.sub_const (fderiv ℝ Ψ (f x) (g i x))
        simpa using h7.enorm
    have hlim : Tendsto (fun n => (C : ℝ≥0∞) * eLpNorm (frameDeriv e i (v n) - g i) 1 ν + eLpNorm
        (fun x => fderiv ℝ Ψ (v n x) (g i x) - fderiv ℝ Ψ (f x) (g i x)) 1 ν) atTop (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul h6 (Or.inr (ENNReal.coe_ne_top (r := C)))).add hzero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun n => ?_
    have heq : ((fun x => fderiv ℝ Ψ (v n x) (frameDeriv e i (v n) x)) -
        fun x => fderiv ℝ Ψ (f x) (g i x)) =
        (fun x => fderiv ℝ Ψ (v n x) ((frameDeriv e i (v n) - g i) x)) +
          fun x => fderiv ℝ Ψ (v n x) (g i x) - fderiv ℝ Ψ (f x) (g i x) := by
      funext x
      simp
    rw [heq]
    refine (eLpNorm_add_le (happ (h1 n).1 ((h4 n).sub h5).1)
      ((happ (h1 n).1 h5.1).sub (happ h2.1 h5.1)) le_rfl).trans (add_le_add ?_ le_rfl)
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 1
    exact NNReal.coe_le_coe.1 ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC (v n x)) (norm_nonneg _)))

end IsLocalJet

end FurtherProofs.PropertyP
