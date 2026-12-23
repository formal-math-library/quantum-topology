/-
Orbits of the gauge group are closed in the space of monopole fields.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Norms
import Canon.Lemmas.SeibergWitten.GaugeGroup.Regularity

/-!
# Gauge orbits are closed

If the transforms of a pair under gauge transformations converge in square mean to a smooth pair,
the one-forms of the gauge transformations converge.  So the gauge transformations are bounded in
`L²_1`, a subsequence converges in square mean to a solution of the limiting linear equation, and
this solution is smooth.

## Main results

* `Manifold.isWeakFrameDeriv_of_tendsto`: limits of weak derivatives.
* `FurtherProofs.MonopoleKnot.exists_gaugeField_eq_of_tendsto`: the orbits are closed.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Filter MonopoleFloer SeibergWitten
open FarTopology.InstantonClosed (jetNorm jetNorm_mono)

noncomputable section

/-- Integrals of functions that converge in square mean. -/
theorem MeasureTheory.tendsto_integral_smul_of_eLpNorm {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : X → ℝ} (hc : Continuous c)
    (hcs : HasCompactSupport c) {f : ℕ → X → V} {F : X → V} (hf : ∀ n, MemLp (f n) 2 μ)
    (hF : MemLp F 2 μ) (h : Tendsto (fun n => eLpNorm (f n - F) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, c x • f n x ∂μ) atTop (𝓝 (∫ x, c x • F x ∂μ)) := by
  have h1 := ((Lp.continuous_integral_smul_comp hc hcs (.id ℝ V)).tendsto _).comp
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf F hF).2 h)
  have h2 {g : X → V} (hg : MemLp g 2 μ) :
      ∫ x, c x • ContinuousLinearMap.id ℝ V (hg.toLp g x) ∂μ = ∫ x, c x • g x ∂μ :=
    integral_congr_ae (hg.coeFn_toLp.mono fun x hx => by simp [hx])
  rw [h2 hF] at h1
  exact h1.congr fun n => h2 (hf n)

/-- **Limits of weak derivatives** in square mean. -/
theorem Manifold.isWeakFrameDeriv_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
    {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {i : ι} {f g : ℕ → M → V} {F G : M → V}
    (hf : ∀ n, MemLp (f n) 2 (frameVolume e)) (hg : ∀ n, MemLp (g n) 2 (frameVolume e))
    (hF : MemLp F 2 (frameVolume e)) (hG : MemLp G 2 (frameVolume e))
    (h : ∀ n, IsWeakFrameDeriv he i (f n) (g n))
    (hfF : Tendsto (fun n => eLpNorm (f n - F) 2 (frameVolume e)) atTop (𝓝 0))
    (hgG : Tendsto (fun n => eLpNorm (g n - G) 2 (frameVolume e)) atTop (𝓝 0)) :
    IsWeakFrameDeriv he i F G := fun w hw hc => by
  have := isLocallyFiniteMeasure_frameVolume he
  have hd : Continuous fun x => frameDeriv e i w x + frameDivergence he i x * w x :=
    (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hw
      (by simp)).add ((continuous_frameDivergence he i).mul hw.continuous)
  have h1 {c : M → ℝ} (hc : Continuous c) {f : M → V} (hf : MemLp f 2 (frameVolume e)) :
      Integrable (fun x => c x • f x) (frameVolume e) :=
    memLp_one_iff_integrable.1 (hf.smul
      (hc.memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace c)))
  refine ⟨h1 hw.continuous hG, h1 hd hF, tendsto_nhds_unique
    (tendsto_integral_smul_of_eLpNorm hw.continuous hc hg hG hgG) ?_⟩
  exact ((tendsto_integral_smul_of_eLpNorm hd (HasCompactSupport.of_compactSpace _) hf hF hfF).neg
    ).congr fun n => (h n w hw hc).2.2.symm

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- **Limits of gauge transformations** whose one-forms converge in square mean. -/
theorem exists_subseq_tendsto_gaugeGroup {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y)
    {a : Fin 3 → Y → ℝ} (ha : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (a i))
    (h : ∀ i, Tendsto (fun n => eLpNorm (fun y => ((g n y)⁻¹ * frameDeriv e i (g n) y).im - a i y) 2
      (frameVolume e)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ ∈ gaugeGroup Y,
      (∀ i y, ((γ y)⁻¹ * frameDeriv e i γ y).im = a i y) ∧
      ∀ᵐ y ∂frameVolume e, Tendsto (fun n => g (φ n) y) atTop (𝓝 (γ y)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hdc (n : ℕ) (i : Fin 3) : Continuous (frameDeriv e i (g n)) :=
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hg n).1).continuous
  have hm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Y → V} (hf : Continuous f) :
      MemLp f 2 (frameVolume e) :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  -- the linear equation
  set s : ℕ → Fin 3 → Y → ℝ := fun n i y => ((g n y)⁻¹ * frameDeriv e i (g n) y).im with hs
  have hd (n : ℕ) (i : Fin 3) (y : Y) : frameDeriv e i (g n) y = Complex.I * s n i y * g n y := by
    simp only [hs, inv_eq_conj (hg n)]
    exact frameDeriv_eq_I_mul_im_mul (hg n).1 (hg n).2 i y
  have hsc (n : ℕ) (i : Fin 3) : Continuous (s n i) := by
    simp only [hs, inv_eq_conj (hg n)]
    exact Complex.continuous_im.comp
      ((Complex.continuous_conj.comp (hg n).1.continuous).mul (hdc n i))
  have hdn (n : ℕ) (i : Fin 3) (y : Y) : ‖frameDeriv e i (g n) y‖ = ‖s n i y‖ := by
    simp [hd, (hg n).2 y]
  -- a bound for the functions and their derivatives
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => (h i).eventually_lt_const one_pos)
  set K := eLpNorm (fun _ : Y => (1 : ℂ)) 2 (frameVolume e) +
    ∑ i, (1 + eLpNorm (a i) 2 (frameVolume e)) with hK
  have hKt : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨(hm continuous_const).eLpNorm_ne_top,
    ENNReal.sum_ne_top.2 fun i _ => ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      (hm (ha i).continuous).eLpNorm_ne_top⟩⟩
  obtain ⟨φ, F, hφ, hF, hlim⟩ := SobolevEmbedding.exists_subseq_tendsto_eLpNorm he
    (f := fun n => g (n + N)) (g := fun n i => frameDeriv e i (g (n + N)))
    (fun n => hm (hg _).1.continuous) (fun n i => hm (hdc _ i))
    (fun n i => isWeakFrameDeriv_frameDeriv he i ((hg _).1.of_le (by simp))) (A := K.toNNReal)
    fun n => by
      rw [ENNReal.coe_toNNReal hKt, hK]
      refine add_le_add (eLpNorm_mono fun y => by simp [(hg (n + N)).2 y])
        (Finset.sum_le_sum fun i _ => ?_)
      rw [eLpNorm_congr_norm_ae (ae_of_all _ (hdn (n + N) i))]
      have h1 := eLpNorm_add_le ((hsc (n + N) i).sub (ha i).continuous).aestronglyMeasurable
        (ha i).continuous.aestronglyMeasurable (p := 2) (μ := frameVolume e) one_le_two
      simp only [sub_add_cancel] at h1
      exact h1.trans (add_le_add (hN _ (Nat.le_add_left N n) i).le le_rfl)
  -- the limit is a gauge transformation with the derivatives of the limiting equation
  obtain ⟨ψ, hψ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun n => (hm (hg (φ n + N)).1.continuous).1) hF.1 hlim).exists_seq_tendsto_ae
  have hF1 : ∀ᵐ y ∂frameVolume e, ‖F y‖ = 1 := hae.mono fun y hy =>
    tendsto_nhds_unique hy.norm (by simp [(hg _).2 y])
  have hA (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞ fun y =>
      a i y • ContinuousLinearMap.mul ℝ ℂ Complex.I :=
    (ha i).smul contMDiff_const
  have hA' (i : Fin 3) (y : Y) (z : ℂ) :
      (a i y • ContinuousLinearMap.mul ℝ ℂ Complex.I) z = Complex.I * a i y * z := by
    simp
    ring
  have hG (i : Fin 3) : MemFrameL2Sobolev he 0 fun y => Complex.I * a i y * F y := by
    simpa only [hA'] using MemFrameL2Sobolev.clm_field (k := 0) (hA i) hF
  have hw (i : Fin 3) : IsWeakFrameDeriv he i F fun y => Complex.I * a i y * F y := by
    refine isWeakFrameDeriv_of_tendsto he (fun n => hm (hg (φ n + N)).1.continuous)
      (fun n => hm (hdc (φ n + N) i)) hF (hG i) (fun n => isWeakFrameDeriv_frameDeriv he i
        ((hg _).1.of_le (by simp))) hlim ?_
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (ha i).continuous.continuousOn
    have h1 := ((h i).comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)).add
      (ENNReal.Tendsto.const_mul (a := ‖C‖ₑ) hlim (Or.inr enorm_ne_top))
    rw [mul_zero, add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    have h2 (y : Y) : ‖frameDeriv e i (g (φ n + N)) y - Complex.I * a i y * F y‖ ≤
        ‖s (φ n + N) i y - a i y‖ + ‖C • (g (φ n + N) y - F y)‖ := by
      have h3 : frameDeriv e i (g (φ n + N)) y - Complex.I * a i y * F y =
          Complex.I * (s (φ n + N) i y - a i y : ℝ) * g (φ n + N) y +
            Complex.I * a i y * (g (φ n + N) y - F y) := by
        rw [hd]
        push_cast
        ring
      rw [h3, norm_smul]
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
      · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, (hg _).2 y, mul_one]
      simpa using mul_le_mul_of_nonneg_right ((hC y (mem_univ y)).trans (le_abs_self C))
        (norm_nonneg (g (φ n + N) y - F y))
    refine (eLpNorm_mono_real h2).trans ((eLpNorm_add_le ?_ ?_ one_le_two).trans_eq ?_)
    · exact ((hsc _ i).sub (ha i).continuous).norm.aestronglyMeasurable
    · exact (((hg _).1.continuous.aestronglyMeasurable.sub hF.1).const_smul C).norm
    · rw [eLpNorm_norm, eLpNorm_norm]
      exact congrArg (_ + ·) (eLpNorm_const_smul C (g (φ n + N) - F) 2 _)
  have hF2 : MemFrameL2Sobolev he 1 F := ⟨hF, _, fun i => ⟨hw i, hG i⟩⟩
  obtain ⟨γ, hγ, hγ1, hFγ, hγd⟩ := exists_smooth_gauge_representative (he := he) (γ := F)
    ⟨⟨hF, _, fun i => ⟨hw i, by simpa only [hA'] using hF2.clm_field (hA i)⟩⟩, hF1⟩ ha hw
  refine ⟨fun n => φ (ψ n) + N, fun m n hmn => Nat.add_lt_add_right (hφ (hψ hmn)) N, γ, ⟨hγ, hγ1⟩,
    fun i y => ?_, ?_⟩
  · rw [hγd, mul_comm _ (γ y), inv_mul_cancel_left₀ (norm_ne_zero_iff.1 (by simp [hγ1]))]
    simp
  · filter_upwards [hae, hFγ] with y h1 h2
    rwa [← h2]

variable {he} {u : (x : Y) → TangentSpace (𝓡 3) x} {x : MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Gauge orbits are closed.** -/
theorem exists_gaugeField_eq_of_tendsto {y : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hy : IsSmoothField y) {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y) {k : ℕ}
    (h : Tendsto (fun n => fieldNorm e k (gaugeField he u (g n) y - x)) atTop (𝓝 0)) :
    ∃ g ∈ gaugeGroup Y, gaugeField he u g y = x := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hn := contMDiff_direction he u hu hu0
  have hs (n : ℕ) : IsSmoothField (gaugeField he u (g n) y - x) :=
    have h1 := isSmoothField_gaugeField hn (hg n) hy
    ⟨h1.1.sub hx.1, h1.2.sub hx.2⟩
  have hlim {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℕ → Y → V}
      (hf : ∀ n, Continuous (f n))
      (h1 : ∀ n, jetNorm e k (f n) ≤ 2 ^ k * fieldNorm e k (gaugeField he u (g n) y - x)) :
      Tendsto (fun n => eLpNorm (f n) 2 (frameVolume e)) atTop (𝓝 0) := by
    refine (ENNReal.tendsto_toReal_zero_iff fun n => ((hf n).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top).1 ?_
    have h2 := h.const_mul (2 ^ k)
    rw [mul_zero] at h2
    exact squeeze_zero (fun n => ENNReal.toReal_nonneg)
      (fun n => (jetNorm_mono (Nat.zero_le k) _).trans (h1 n)) h2
  obtain ⟨φ, hφ, γ, hγ, hγa, hae⟩ := exists_subseq_tendsto_gaugeGroup he hg
    (a := fun i p => 1 / 2 * (y.1 p i - x.1 p i))
    (fun i => contMDiff_const.mul ((contMDiff_pi_space.1 hy.1 i).sub (contMDiff_pi_space.1 hx.1 i)))
    fun i => by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hlim (fun n => (contMDiff_pi_space.1 (hs n).1 i).continuous) fun n =>
          (jetNorm_component_le he (hs n) k).2 i) (fun _ => zero_le)
            fun n => eLpNorm_mono fun p => ?_
      have h1 : ((g n p)⁻¹ * frameDeriv e i (g n) p).im - 1 / 2 * (y.1 p i - x.1 p i) =
          -(1 / 2) * (gaugeField he u (g n) y - x).1 p i := by
        simp [gaugeField]
        ring
      rw [h1, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  refine ⟨γ, hγ, Prod.ext (funext fun p => funext fun i => ?_) ?_⟩
  · simp only [gaugeField, hγa]
    ring
  · obtain ⟨ψ, hψ, hψ'⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      (fun n => (isSmoothField_gaugeField hn (hg (φ n)) hy).2.continuous.aestronglyMeasurable)
      hx.2.continuous.aestronglyMeasurable ((hlim (fun n => (hs n).2.continuous) fun n =>
        (jetNorm_component_le he (hs n) k).1).comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
    refine (Continuous.ae_eq_iff_eq (frameVolume e) (isSmoothField_gaugeField hn hγ
      hy).2.continuous hx.2.continuous).1 ?_
    filter_upwards [hae, hψ'] with p h1 h2
    refine tendsto_nhds_unique ?_ h2
    have h3 : Continuous fun z => spinorSMul (direction he u p) z (y.2 p) :=
      continuous_const.mul ((Quaternion.continuous_coe.comp Complex.continuous_re).sub
        (Complex.continuous_im.smul continuous_const))
    exact (h3.tendsto _).comp (h1.comp hψ.tendsto_atTop)

end FurtherProofs.MonopoleKnot
