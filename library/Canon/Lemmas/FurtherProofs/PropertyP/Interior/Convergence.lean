/-
Solutions of quadratic equations of Dirac type which are close in the mean are close with their
derivatives.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.FrameFamily

/-!
# Convergence of solutions on framed four-manifolds

Consider the solutions on an open subset `O` of a framed four-manifold of a quadratic equation of
Dirac type.  Solutions which are close to a given one in `L⁴` are close to it on compact sets,
together with their derivatives along the frame.

## Main result

* `FurtherProofs.PropertyP.IsFrameSolution.exists_norm_sub_le`.
-/

open MeasureTheory Module Filter Topology Metric Set Manifold DiracSystem
open FurtherProofs.PropertyP.Interior
open scoped ContDiff ENNReal NNReal

namespace FurtherProofs.PropertyP

/-- Functions which tend to zero in `L⁴` on a set tend to zero in square mean on its subsets of
finite measure. -/
private theorem tendsto_integral_norm_sq {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {U K : Set X} (hKU : K ⊆ U) (hK : μ K ≠ ⊤) {g : ℕ → X → V}
    (hg : ∀ n, AEStronglyMeasurable (g n) (μ.restrict K))
    (h : Tendsto (fun n => eLpNorm (g n) 4 (μ.restrict U)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in K, ‖g n x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => eLpNorm (g n) 2 (μ.restrict K)) atTop (𝓝 0) := by
    have h2 : μ.restrict K univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal) ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
      rwa [Measure.restrict_apply_univ]
    have h3 := ENNReal.Tendsto.mul_const h (.inr h2)
    rw [zero_mul] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
      (fun _ => zero_le) fun n => ?_
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 4) (by norm_num)
      (hg n)).trans (mul_le_mul' (eLpNorm_mono_measure _ (Measure.restrict_mono hKU le_rfl)) le_rfl)
  have h4 : ∀ n, ∫ x in K, ‖g n x‖ ^ 2 ∂μ = (eLpNorm (g n) 2 (μ.restrict K) ^ (2 : ℝ)).toReal :=
    fun n => by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
      ((hg n).norm.pow 2)]
    have h5 := eLpNorm_nnreal_pow_eq_lintegral (f := g n) (μ := μ.restrict K) (p := 2) two_ne_zero
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h5
    rw [h5]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  simp only [h4]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    ((h1.ennrpow_const 2).trans_eq (by simp))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin 4 → V →L[ℝ] W}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {O : Set M} {c₀ : M → W} {c₁ : M → V →L[ℝ] W} {c₂ : M → V →L[ℝ] V →L[ℝ] W} {w₀ : M → V}

/-- The local statement. -/
private theorem exists_norm_sub_le_nhds (hγ : IsDiracSymbol γ) (he : IsLocalFrameOn I E ∞ e univ)
    (hc : IsQuadraticEquation I O c₀ c₁ c₂) (h₀ : IsFrameSolution γ e O c₀ c₁ c₂ w₀) {p : M}
    (hp : p ∈ O) {ε : ℝ} (hε : 0 < ε) : ∃ t ∈ 𝓝 p, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ w : M → V,
      IsFrameSolution γ e O c₀ c₁ c₂ w → eLpNorm (w - w₀) 4 ((frameVolume e).restrict O) ≤ δ →
        ∀ x ∈ t, ‖w x - w₀ x‖ ≤ ε ∧ ∀ i, ‖frameDeriv e i w x - frameDeriv e i w₀ x‖ ≤ ε := by
  obtain ⟨θ, R, X, ψ, hR, hψ, hU, hθ, hψθ⟩ := exists_isCoordinates he hc.isOpen hp
  set U := ball (θ p) R
  set B := closedBall (θ p) (R / 2)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBU : B ⊆ U := closedBall_subset_ball (half_lt_self hR)
  refine ⟨{x | ψ (θ x) = x ∧ θ x ∈ B}, hψθ.and (hθ.continuousAt.eventually
    (closedBall_mem_nhds _ (half_pos hR))), ?_⟩
  by_contra! hcon
  choose w hw hwδ x hx hbad using fun n : ℕ => hcon ((n + 1 : ℝ≥0)⁻¹) (by positivity)
  set y : ℕ → EuclideanSpace ℝ (Fin 4) := fun n => θ (x n)
  have hy : ∀ n, y n ∈ B := fun n => (hx n).2
  have hlim : Tendsto (fun n => eLpNorm (w n - w₀) 4 ((frameVolume e).restrict O)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hwδ
    rw [← ENNReal.coe_zero, ENNReal.tendsto_coe]
    refine NNReal.tendsto_coe.1 (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => ?_)
    simp
  have hψm : AEMeasurable ψ (volume.restrict U) :=
    hψ.contMDiffOn.continuousOn.aemeasurable measurableSet_ball
  have hcont : ∀ {v : M → V}, IsFrameSolution γ e O c₀ c₁ c₂ v → ContinuousOn (v ∘ ψ) U :=
    fun hv => hv.contMDiffOn.continuousOn.comp hψ.contMDiffOn.continuousOn hU
  have hlim' : Tendsto (fun n => eLpNorm (fun z => (1 : ℝ) • ((w n ∘ ψ) z - (w₀ ∘ ψ) z) - 0) 4
      (volume.restrict U)) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := hψ.exists_map_le
    have h1 : (volume.restrict U).map ψ ≤ C • (frameVolume e).restrict O := by
      refine Measure.le_iff.2 fun s hs => ?_
      rw [Measure.smul_apply, Measure.restrict_apply hs, ← Measure.smul_apply]
      refine le_trans ?_ (hC _)
      rw [Measure.map_apply_of_aemeasurable hψm hs,
        Measure.map_apply_of_aemeasurable hψm (hs.inter hc.isOpen.measurableSet), preimage_inter,
        Measure.restrict_apply' measurableSet_ball, Measure.restrict_apply' measurableSet_ball]
      exact measure_mono fun z hz => ⟨⟨hz.1, hU hz.2⟩, hz.2⟩
    have h2 : ∀ n, eLpNorm (fun z => (1 : ℝ) • ((w n ∘ ψ) z - (w₀ ∘ ψ) z) - 0) 4
        (volume.restrict U) ≤ (C : ℝ≥0∞) ^ (1 / (4 : ℝ≥0∞)).toReal •
          eLpNorm (w n - w₀) 4 ((frameVolume e).restrict O) := fun n => by
      have h3 : AEStronglyMeasurable (w n - w₀) ((frameVolume e).restrict O) :=
        ((hw n).contMDiffOn.continuousOn.sub h₀.contMDiffOn.continuousOn).aestronglyMeasurable
          hc.isOpen.measurableSet
      refine le_trans (le_of_eq ?_) (eLpNorm_le_of_measure_le_smul h1)
      rw [eLpNorm_map_measure (h3.mono_ac ?_) hψm]
      · simp only [one_smul, sub_zero]
        rfl
      · exact (Measure.absolutelyContinuous_of_le h1).trans Measure.smul_absolutelyContinuous
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) h2
    have h3 := ENNReal.Tendsto.const_mul hlim (.inr (ENNReal.rpow_ne_top_of_nonneg
      (ENNReal.toReal_nonneg (a := 1 / 4)) (ENNReal.coe_ne_top (r := C))))
    rwa [mul_zero] at h3
  have hS := hc.comp hγ hψ hU
  have hS₀ := h₀.comp hc.isOpen hψ hU
  have hSn := fun n => (hw n).comp hc.isOpen hψ hU
  have key : ∀ k, Tendsto (fun n => (1 : ℝ) • (iteratedFDeriv ℝ k (w n ∘ ψ) (y n) -
      iteratedFDeriv ℝ k (w₀ ∘ ψ) (y n)) - iteratedFDeriv ℝ k (fun _ => (0 : V)) (y n)) atTop
        (𝓝 0) := fun k => by
    refine hS.tendsto_iteratedFDeriv_sub (μ := volume) finrank_euclideanSpace_fin hSn hS₀
      (hS.isBddSobolev finrank_euclideanSpace_fin hSn fun K hK hKU => ?_)
      (fun k => isBddSobolev_const isOpen_ball k contDiffOn_const)
      (fun n => ⟨contDiffOn_const, fun _ _ => by simp [applySystem]⟩)
      (fun K hK hKU => ?_) hB hBU hy k
    · obtain ⟨δ, C, hδ, hC⟩ := h₀.exists_norm_le hγ he hc
        (hK.image_of_continuousOn (hψ.contMDiffOn.continuousOn.mono hKU))
        ((image_mono hKU).trans hU.image_subset)
      refine ⟨C, ?_⟩
      filter_upwards [hlim.eventually (Iic_mem_nhds (ENNReal.coe_pos.2 hδ))] with n hn z hz
      exact hC _ (hw n) hn _ (mem_image_of_mem ψ hz)
    · exact tendsto_integral_norm_sq hKU hK.measure_lt_top.ne (fun n =>
        (((((hcont (hw n)).sub (hcont h₀)).const_smul 1).sub continuousOn_const).mono
          hKU).aestronglyMeasurable hK.measurableSet) hlim'
  have h0 : Tendsto (fun n => w n (x n) - w₀ (x n)) atTop (𝓝 0) := by
    refine (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 4)) V
      0).continuous.tendsto _).comp (key 0)).congr fun n => ?_
    simp [(hx n).1, y]
  have h1 : ∀ i, Tendsto (fun n => frameDeriv e i (w n) (x n) - frameDeriv e i w₀ (x n)) atTop
      (𝓝 0) := fun i => by
    obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn
      ((hψ.isFieldFrame.contDiffOn i).continuousOn.mono hBU)
    have h2 := (key 1).norm.mul_const C
    rw [norm_zero, zero_mul] at h2
    refine squeeze_zero_norm (fun n => ?_) h2
    have hd : ∀ {v : M → V}, IsFrameSolution γ e O c₀ c₁ c₂ v → frameDeriv e i v (x n) =
        fderiv ℝ (v ∘ ψ) (y n) (X i (y n)) := fun hv => by
      have h3 : ψ (y n) = x n := (hx n).1
      rw [hψ.fderiv_comp (hBU (hy n)) ((hv.contMDiffOn.contMDiffAt (hc.isOpen.mem_nhds
        (hU (hBU (hy n))))).mdifferentiableAt (by simp)), h3]
    rw [hd (hw n), hd h₀]
    have h3 := ((1 : ℝ) • (iteratedFDeriv ℝ 1 (w n ∘ ψ) (y n) -
      iteratedFDeriv ℝ 1 (w₀ ∘ ψ) (y n)) - iteratedFDeriv ℝ 1 (fun _ => (0 : V)) (y n)).le_opNorm
        fun _ => X i (y n)
    simpa [iteratedFDeriv_one_apply] using
      h3.trans (mul_le_mul_of_nonneg_left (by simpa using hC _ (hy n)) (norm_nonneg _))
  have h2 : ∀ {f : ℕ → V}, Tendsto f atTop (𝓝 0) → ∀ᶠ n in atTop, ‖f n‖ ≤ ε := fun h =>
    h.norm.eventually_le_const (norm_zero.trans_lt hε)
  obtain ⟨n, hn, hn'⟩ := ((h2 h0).and (eventually_all.2 fun i => h2 (h1 i))).exists
  obtain ⟨i, hi⟩ := hbad n hn
  exact hi.not_ge (hn' i)

/-- **Solutions which are close to a given one in `L⁴`** are close to it on compact sets, together
with their derivatives along the frame. -/
theorem IsFrameSolution.exists_norm_sub_le (hγ : IsDiracSymbol γ)
    (he : IsLocalFrameOn I E ∞ e univ) (hc : IsQuadraticEquation I O c₀ c₁ c₂)
    (h₀ : IsFrameSolution γ e O c₀ c₁ c₂ w₀) {K : Set M} (hK : IsCompact K) (hKO : K ⊆ O) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ w : M → V, IsFrameSolution γ e O c₀ c₁ c₂ w →
      eLpNorm (w - w₀) 4 ((frameVolume e).restrict O) ≤ δ → ∀ x ∈ K, ‖w x - w₀ x‖ ≤ ε ∧
        ∀ i, ‖frameDeriv e i w x - frameDeriv e i w₀ x‖ ≤ ε := by
  refine hK.induction_on ⟨1, one_pos, fun _ _ _ x hx => absurd hx (notMem_empty x)⟩
    (fun s t hst ⟨δ, hδ, h⟩ => ⟨δ, hδ, fun w hw hwδ x hx => h w hw hwδ x (hst hx)⟩)
    (fun s t ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩ => ⟨min δ δ', lt_min hδ hδ', fun w hw hwδ x hx => ?_⟩)
    fun p hp => ?_
  · rw [ENNReal.coe_min] at hwδ
    exact hx.elim (h w hw (hwδ.trans (min_le_left _ _)) x)
      (h' w hw (hwδ.trans (min_le_right _ _)) x)
  · obtain ⟨t, ht, h⟩ := exists_norm_sub_le_nhds hγ he hc h₀ (hKO hp) hε
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, h⟩

end FurtherProofs.PropertyP
