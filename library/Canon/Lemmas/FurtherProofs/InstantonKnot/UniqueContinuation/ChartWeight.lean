/-
The weighted estimate for operators of Dirac type near one point.
-/
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Continuation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Interior
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.NeckWeight

/-!
# The weighted estimate near a point

Let `t` be a function on a Riemannian manifold without critical point at `p`.  Operators of Dirac
type satisfy a Carleman estimate near `p`, with the weights `exp (l / 2 * (t - b) ^ 2)`.  In a chart
and a gauge this is the estimate for systems of Dirac type on a Euclidean space.

## Main result

* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_weight_le_near`: the estimate.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Module Manifold MeasureTheory Filter
open DiracUniqueContinuation (IsDiracType dirDeriv)
open FurtherProofs.PropertyP (IsDiracSymbol neckWeight contDiff_neckWeight)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W}
  [BoundarylessManifold I M]

/-- The domain of a gauge in a chart. -/
private def chartDomain (T : MetricFrame I M n) (k : T.Index) (c : M) : Set E :=
  (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' T.source k

omit [FiniteDimensional ℝ E] in
private theorem isOpen_chartDomain (k : T.Index) (c : M) : IsOpen (chartDomain T k c) :=
  (continuousOn_extChartAt_symm c).isOpen_inter_preimage
    (isOpen_extChartAt_target_of_boundaryless c) (T.isOpen_source k)

/-- **Operators of Dirac type in coordinates.** -/
private theorem exists_isDiracType (hγ : IsDiracSymbol γ) {k : T.Index} {c : M}
    (hk : c ∈ T.source k) (i₀ : Fin n) :
    ∃ (e : Fin n → E) (β : Fin n → E → V →L[ℝ] V), Submodule.span ℝ (range e) = ⊤ ∧
      IsDiracType β (chartDomain T k c) ∧
      ∀ r : M → V, ∀ y ∈ chartDomain T k c,
        MDifferentiableAt I 𝓘(ℝ, V) r ((extChartAt I c).symm y) →
          ∑ i, β i y (dirDeriv e (r ∘ (extChartAt I c).symm) i y) =
            ContinuousLinearMap.adjoint (γ i₀)
              (∑ j, γ j (frameDeriv (T.gauge k) j r ((extChartAt I c).symm y))) := by
  obtain ⟨b, -⟩ := T.exists_basis_chartVectorField k c (mem_extChartAt_target c)
    (by rwa [extChartAt_to_inv])
  set σ : Fin n → V →L[ℝ] V := fun j => ContinuousLinearMap.adjoint (γ i₀) ∘L γ j
  have hσ : ∀ w, ‖ContinuousLinearMap.adjoint (γ i₀) w‖ = ‖w‖ := fun w => by
    rw [← hγ.norm_map i₀, hγ.apply_adjoint_apply]
  set a : Fin n → E → E := fun j y => chartVectorField (T.gauge k j) c y
  refine ⟨b, fun i y => ∑ j, b.coord i (a j y) • σ j, b.span_eq, ⟨fun i => ?_, fun y hy ξ hξ => ?_⟩,
    fun r y hy hr => ?_⟩
  · refine ContDiffOn.sum fun j _ => ContDiffOn.smul (f := fun y => b.coord i (a j y))
      (g := fun _ => σ j) (fun y hy => ?_) contDiffOn_const
    exact (((b.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp y
      (T.contDiffAt_chartVectorField k j c hy.1 hy.2)).of_le (by simp)).contDiffWithinAt
  · obtain ⟨b', hb'⟩ := T.exists_basis_chartVectorField k c hy.1 hy.2
    set η : Fin n → ℝ := fun j => ∑ i, ξ i * b.coord i (a j y)
    have hη : η ≠ 0 := fun h => hξ (by
      have h1 : ∑ i, ξ i • b.coord i = 0 := b'.ext fun j => by
        have h2 := congrFun h j
        simp only [η, Pi.zero_apply] at h2
        simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
          hb' j] using h2
      funext i
      have h2 := LinearMap.congr_fun h1 (b i)
      simpa [Finsupp.single_apply] using h2)
    obtain ⟨m, hm⟩ := Function.ne_iff.1 hη
    have hpos : 0 < ∑ j, η j ^ 2 := Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨m, Finset.mem_univ m, sq_pos_iff.2 hm⟩
    refine ⟨√(∑ j, η j ^ 2), Real.sqrt_pos.2 hpos, fun v => ?_⟩
    have h1 : DiracUniqueContinuation.symbol (fun i y => ∑ j, b.coord i (a j y) • σ j) ξ y v =
        ContinuousLinearMap.adjoint (γ i₀) (∑ j, η j • γ j v) := by
      simp only [DiracUniqueContinuation.symbol_apply, σ, η, map_sum, map_smul,
        _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, Finset.smul_sum,
        smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    rw [h1, hσ, ← Real.sqrt_sq (norm_nonneg (∑ j, η j • γ j v)), hγ.norm_sum_smul_sq,
      Real.sqrt_mul hpos.le, Real.sqrt_sq (norm_nonneg v)]
  · have hd (j : Fin n) : frameDeriv (T.gauge k) j r ((extChartAt I c).symm y) =
        fderiv ℝ (r ∘ (extChartAt I c).symm) y (a j y) :=
      (fderiv_comp_extChartAt_symm_chartVectorField (T.gauge k j) c hy.1 hr).symm
    simp only [hd, σ, dirDeriv, map_sum, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← b.sum_repr (a j y)]
    simp only [map_sum, map_smul]
    rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Integrals over a compact part of a chart. -/
private theorem exists_integral_le (T : MetricFrame I M n) (c : M) {K : Set E} (hK : IsCompact K)
    (hKc : K ⊆ (extChartAt I c).target) : ∃ D > 0, ∀ g : M → ℝ, Continuous g → 0 ≤ g →
      (∀ x ∉ (extChartAt I c).symm '' K, g x = 0) →
        ∫ x, g x ∂T.volume ≤
          D * ∫ y in K, g ((extChartAt I c).symm y) ∂(finBasis ℝ E).addHaar ∧
        ∫ y in K, g ((extChartAt I c).symm y) ∂(finBasis ℝ E).addHaar ≤
          D * ∫ x, g x ∂T.volume := by
  set φ := extChartAt I c
  set ρ : E → ℝ := fun y => (chartDensity T.frame c y).toReal
  have hρ : ContinuousOn ρ K := (T.contDiffOn_toReal_chartDensity c).continuousOn.mono hKc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hρ
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn
    (hρ.inv₀ fun y hy => (T.toReal_chartDensity_pos c (hKc hy)).ne')
  refine ⟨max 1 (max C C'), one_pos.trans_le (le_max_left _ _), fun g hg hg0 h0 => ?_⟩
  have hgc : ContinuousOn (fun y => g (φ.symm y)) K :=
    hg.comp_continuousOn ((continuousOn_extChartAt_symm c).mono hKc)
  have h1 : ∫ x, g x ∂T.volume = ∫ y in K, ρ y * g (φ.symm y) ∂(finBasis ℝ E).addHaar := by
    have h2 (x : M) (hx : x ∉ (chartAt H c).source) : g x = 0 := h0 x fun ⟨y, hy, hyx⟩ => hx (by
      rw [← hyx, ← extChartAt_source I]
      exact φ.map_target (hKc hy))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h2, frameVolume_restrict_chartAt_source,
      T.integral_chartVolume c hg.aestronglyMeasurable]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_extChartAt_target I c) hKc fun y hy => ?_)
    rw [h0, smul_zero]
    rintro ⟨z, hz, h⟩
    exact hy.2 (φ.symm.injOn (hKc hz) hy.1 h ▸ hz)
  have i1 := hgc.integrableOn_compact (μ := (finBasis ℝ E).addHaar) hK
  have i2 := (hρ.mul hgc).integrableOn_compact (μ := (finBasis ℝ E).addHaar) hK
  rw [h1, ← integral_const_mul, ← integral_const_mul]
  refine ⟨setIntegral_mono_on i2 (i1.const_mul _) hK.measurableSet fun y hy => ?_,
    setIntegral_mono_on i1 (i2.const_mul _) hK.measurableSet fun y hy => ?_⟩
  · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hC y hy).trans
      ((le_max_left _ _).trans (le_max_right _ _)))) (hg0 _)
  · have h2 := T.toReal_chartDensity_pos c (hKc hy)
    have h3 : (ρ y)⁻¹ ≤ max 1 (max C C') := (le_abs_self _).trans ((hC' y hy).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
    rw [← mul_assoc]
    refine le_mul_of_one_le_left (hg0 _) ?_
    rwa [← inv_le_iff_one_le_mul₀ h2]

/-- The squared weight. -/
private theorem norm_neckWeight_smul_sq {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (l b s : ℝ) (v : Z) :
    ‖neckWeight l b s • v‖ ^ 2 = Real.exp (l * (s - b) ^ 2) * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (PropertyP.neckWeight_pos l b s).le, neckWeight,
    ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- A function without critical point at `p` in the chart at `p`. -/
private theorem fderiv_comp_extChartAt_ne_zero (T : MetricFrame I M n) {t : M → ℝ} {p : M}
    (ht : MDifferentiableAt I 𝓘(ℝ) t p) (hdt : mfderiv I 𝓘(ℝ) t p ≠ 0) :
    fderiv ℝ (t ∘ (extChartAt I p).symm) (extChartAt I p p) ≠ 0 := fun h0 => hdt (by
  refine ContinuousLinearMap.coe_injective
    (((T.isLocalFrameOn_gauge _).toBasisAt (T.mem_source_index p)).ext fun j => ?_)
  have h1 := fderiv_comp_extChartAt_symm_chartVectorField (T.gauge (T.index p) j) p
    (mem_extChartAt_target p) (h := t) (by rwa [extChartAt_to_inv])
  rw [h0, _root_.zero_apply, extChartAt_to_inv] at h1
  rw [IsLocalFrameOn.toBasisAt_coe]
  exact h1.symm)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [FiniteDimensional ℝ W] in
/-- The operator in a gauge. -/
private theorem norm_sum_frameDeriv_le (hF : IsParallelSymbol F F' γ) {k : T.Index} {x : M}
    (hk : x ∈ T.source k) {u : M → V} (hu : F.IsDiffAt u x) :
    ‖∑ i, γ i (frameDeriv (T.gauge k) i (F.read k u) x)‖ ≤
      ‖∑ i, γ i (F.deriv i u x)‖ + ‖∑ i, γ i ∘L F.gaugeForm k i x‖ * ‖u x‖ := by
  have h1 := (isParallelSymbol_iff.1 hF).turn hk (F.gradient u x)
  have h2 : symbolMap γ (F.forms.turn k x (F.gradient u x)) =
      ∑ i, γ i (frameDeriv (T.gauge k) i (F.read k u) x) +
        (∑ i, γ i ∘L F.gaugeForm k i x) (F.turn k x (u x)) := by
    rw [symbolMap_apply, _root_.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.comp_apply, ← map_add]
    exact congrArg (γ i) (MetricBundle.forms_read_gradient hk hu i)
  simp only [ContinuousLinearMap.coe_coe] at h1
  rw [h2] at h1
  rw [eq_sub_of_add_eq h1.symm]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [LinearIsometryEquiv.norm_map, symbolMap_apply]
    simp only [MetricBundle.gradient_apply]
    exact le_rfl
  · exact ((∑ i, γ i ∘L F.gaugeForm k i x).le_opNorm _).trans_eq
      (by rw [LinearIsometryEquiv.norm_map])

variable [NeZero n]

/-- **The weighted estimate** for operators of Dirac type near a point where the function `t` is not
critical. -/
theorem IsParallelSymbol.exists_weight_le_near (hF : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) {t : M → ℝ} {U : Set M} (hU : IsOpen U)
    (ht : ContMDiffOn I 𝓘(ℝ) ∞ t U) {p : M} (hp : p ∈ U) (hdt : mfderiv I 𝓘(ℝ) t p ≠ 0) :
    ∃ K ∈ 𝓝 p, ∃ η > 0, ∃ C l₀ : ℝ, ∀ l ≥ l₀, ∀ (b : ℝ) (u : M → V), F.IsSmooth u →
      tsupport u ⊆ K → (∀ x, u x ≠ 0 → |t x - b| ≤ η) →
        l * ∫ x, ‖neckWeight l b (t x) • u x‖ ^ 2 ∂T.volume ≤
          C * ∫ x, ‖neckWeight l b (t x) • ∑ i, γ i (F.deriv i u x)‖ ^ 2 ∂T.volume := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · refine ⟨univ, univ_mem, 1, one_pos, 0, 0, fun l _ b u _ _ _ => ?_⟩
    simp [Subsingleton.elim _ (0 : V)]
  have := FiniteDimensional.proper ℝ E
  set k := T.index p
  have hk := T.mem_source_index p
  set φ := extChartAt I p
  obtain ⟨e, β, he, hβ, hβu⟩ := exists_isDiracType (I := I) hγ hk 0
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq V zero_le_one
  -- the part of the chart where `t` has no critical points
  set t' : E → ℝ := t ∘ φ.symm
  set Ω₁ : Set E := φ.target ∩ φ.symm ⁻¹' (T.source k ∩ U)
  have hΩ₁ : IsOpen Ω₁ := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target_of_boundaryless p) ((T.isOpen_source k).inter hU)
  have hsub₁ : Ω₁ ⊆ chartDomain T k p := fun y hy => ⟨hy.1, hy.2.1⟩
  have ht₁ : ContDiffOn ℝ 2 t' Ω₁ := (contMDiffOn_iff_contDiffOn.1 (ht.comp
    ((contMDiffOn_extChartAt_symm (n := ∞) p).mono inter_subset_left) fun y hy => hy.2.2)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hdc : ContinuousOn (DiracUniqueContinuation.differential e t') Ω₁ :=
    continuousOn_pi.2 fun i => DiracUniqueContinuation.continuousOn_dirDeriv e hΩ₁
      (ht₁.of_le one_le_two) i
  set Ω := Ω₁ ∩ DiracUniqueContinuation.differential e t' ⁻¹' {ξ | ξ ≠ 0}
  have hΩ : IsOpen Ω := hdc.isOpen_inter_preimage hΩ₁ isOpen_ne
  have hpΩ : φ p ∈ Ω := by
    refine ⟨⟨mem_extChartAt_target p, ?_⟩, fun h => ?_⟩
    · rw [mem_preimage, extChartAt_to_inv]
      exact ⟨hk, hp⟩
    · refine fderiv_comp_extChartAt_ne_zero T
        ((ht.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)) hdt ?_
      ext y
      have hy : y ∈ Submodule.span ℝ (range e) := he ▸ Submodule.mem_top
      refine Submodule.span_induction (p := fun y _ => fderiv ℝ t' (φ p) y = 0) ?_ (map_zero _)
        (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
        (fun c _ _ h1 => by rw [map_smul, h1, smul_zero]) hy
      rintro _ ⟨i, rfl⟩
      exact congrFun h i
  have hβ' : IsDiracType β Ω := hβ.mono fun y hy => hsub₁ hy.1
  have ht' : ContDiffOn ℝ 2 t' Ω := ht₁.mono inter_subset_left
  have hdt' : ∀ y ∈ Ω, DiracUniqueContinuation.differential e t' y ≠ 0 := fun y hy => hy.2
  obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hpΩ)
  set K' := Metric.closedBall (φ p) r
  have hK' : IsCompact K' := isCompact_closedBall _ _
  have hK'φ : K' ⊆ φ.target := fun y hy => (hrΩ hy).1.1
  obtain ⟨c, hc, hell⟩ := hβ'.exists_elliptic (e := e) hv₀ hΩ ht' hdt' hK' hrΩ
  obtain ⟨η, hη, l₀, hcarl⟩ := (hβ'.splitting hv₀ hΩ ht' hdt').exists_carleman
    (finBasis ℝ E).addHaar hΩ hK' hrΩ hc hell
  obtain ⟨D, hD, hDK⟩ := exists_integral_le T p hK' hK'φ
  -- the part `K` of the manifold and the terms of order zero
  set K := φ.symm '' K' with hKdef
  have hK : IsCompact K := hK'.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hK'φ)
  have hKp : K ∈ 𝓝 p := by
    rw [hKdef, φ.symm_image_eq_source_inter_preimage hK'φ]
    exact inter_mem (extChartAt_source_mem_nhds p) ((continuousAt_extChartAt p).preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ hr))
  have hKk : K ⊆ T.source k := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hrΩ hy).1.2.1
  have hKU : K ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hrΩ hy).1.2.2
  obtain ⟨G, hG⟩ := hK.exists_bound_of_continuousOn (f := fun x => ∑ i, γ i ∘L F.gaugeForm k i x)
    (continuousOn_finsetSum _ fun i _ => continuousOn_const.clm_comp
      ((F.continuousOn_gaugeForm k i).mono hKk))
  obtain ⟨B, hB⟩ := hK'.exists_bound_of_continuousOn
    ((hβ'.contDiffOn_normalizer (e := e) hv₀ hΩ ht' hdt').continuousOn.mono hrΩ)
  refine ⟨K, hKp, η, hη, 32 * D ^ 2 * B ^ 2, max l₀ (32 * B ^ 2 * G ^ 2),
    fun l hl b u hu huK hub => ?_⟩
  have huc : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport u) huK
  set Du : M → W := fun x => ∑ i, γ i (F.deriv i u x)
  have hDu : F'.IsSmooth Du := by
    simpa [MetricBundle.gradient_apply] using
      (isParallelSymbol_iff.1 hF).isSmooth (MetricBundle.isSmooth_gradient hu)
  -- the section in the chart
  set w : E → V := Ω.indicator fun y => F.read k u (φ.symm y)
  have hu0 {x : M} (hx : x ∉ K) : u x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (huK h)
  have hwr {y : E} (hy : y ∈ Ω) : w y = F.read k u (φ.symm y) := indicator_of_mem hy _
  have hru : ContMDiffOn I 𝓘(ℝ, V) ∞ (F.read k u) (T.source k) := fun x hx =>
    ((MetricBundle.isSmoothAt_iff hx).1 (hu.isSmoothAt x)).contMDiffWithinAt
  have hw : ContDiffOn ℝ 2 w Ω := ((contMDiffOn_iff_contDiffOn.1 (hru.comp
    ((contMDiffOn_extChartAt_symm (n := ∞) p).mono fun y hy => hy.1.1) fun y hy =>
      hy.1.2.1)).congr fun y hy => hwr hy).of_le (WithTop.coe_le_coe.2 le_top)
  have hw0 : ∀ y ∉ K', w y = 0 := fun y hy => by
    by_cases hyΩ : y ∈ Ω
    · rw [hwr hyΩ, MetricBundle.read, hu0, map_zero]
      rintro ⟨z, hz, h⟩
      exact hy (φ.symm.injOn (hK'φ hz) hyΩ.1.1 h ▸ hz)
    · exact indicator_of_notMem hyΩ _
  have hwn {y : E} (hy : y ∈ K') : ‖w y‖ = ‖u (φ.symm y)‖ := by
    rw [hwr (hrΩ hy), MetricBundle.read, LinearIsometryEquiv.norm_map]
  have h1 := hcarl l ((le_max_left _ _).trans hl) b w hw hw0 fun y hy => by
    have hyK : y ∈ K' := by_contra fun h => hy (hw0 y h)
    exact hub _ fun h => hy (norm_eq_zero.1 ((hwn hyK).trans (by rw [h, norm_zero])))
  -- the functions on the manifold
  have hexp (h : M → ℝ) (hh : Continuous h) (h0 : ∀ x ∉ tsupport u, h x = 0) :
      Continuous fun x => Real.exp (l * (t x - b) ^ 2) * h x := by
    refine continuous_of_tsupport fun x hx => ?_
    have hxU : x ∈ U := hKU (huK (closure_minimal (Function.support_subset_iff'.2 fun x hx => by
      rw [h0 x hx, mul_zero]) (isClosed_tsupport u) hx))
    exact ((((ht.continuousOn.continuousAt (hU.mem_nhds hxU)).sub_const b).pow 2).const_mul l
      |>.rexp).mul hh.continuousAt
  set g₁ : M → ℝ := fun x => Real.exp (l * (t x - b) ^ 2) * ‖u x‖ ^ 2
  set g₂ : M → ℝ := fun x => Real.exp (l * (t x - b) ^ 2) * ‖Du x‖ ^ 2
  have hDu0 (x : M) (hx : x ∉ tsupport u) : Du x = 0 := by
    simp [Du, MetricBundle.deriv_eq_zero_of_notMem_tsupport _ hx]
  have hg₁ : Continuous g₁ := hexp _ (by
    simpa only [real_inner_self_eq_norm_sq] using (hu.contMDiff_inner hu).continuous) fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hg₂ : Continuous g₂ := hexp _ (by
    simpa only [real_inner_self_eq_norm_sq] using (hDu.contMDiff_inner hDu).continuous)
      fun x hx => by simp [hDu0 x hx]
  have h2 := (hDK g₁ hg₁ (fun x => by positivity) fun x hx => by simp [g₁, hu0 hx]).1
  have h3 := (hDK g₂ hg₂ (fun x => by positivity) fun x hx => by
    simp [g₂, hDu0 x fun h => hx (huK h)]).2
  -- the estimate in the chart
  have hc₁ : ContinuousOn (fun y => g₁ (φ.symm y)) K' :=
    hg₁.comp_continuousOn ((continuousOn_extChartAt_symm p).mono hK'φ)
  have hc₂ : ContinuousOn (fun y => g₂ (φ.symm y)) K' :=
    hg₂.comp_continuousOn ((continuousOn_extChartAt_symm p).mono hK'φ)
  set μ₀ := (finBasis ℝ E).addHaar
  have i₁ := hc₁.integrableOn_compact (μ := μ₀) hK'
  have i₂ := hc₂.integrableOn_compact (μ := μ₀) hK'
  have h4 : ∫ y, Real.exp (l * (t' y - b) ^ 2) * ‖w y‖ ^ 2 ∂μ₀ =
      ∫ y in K', g₁ (φ.symm y) ∂μ₀ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K') fun y hy => by simp [hw0 y hy]]
    exact setIntegral_congr_fun hK'.measurableSet fun y hy => by simp only [hwn hy, g₁]; rfl
  set P := hβ'.splitting hv₀ hΩ ht' hdt'
  have h5 : ∫ y, Real.exp (l * (t' y - b) ^ 2) * ‖P.along w y + P.tang w y‖ ^ 2 ∂μ₀ ≤
      2 * B ^ 2 * (∫ y in K', g₂ (φ.symm y) ∂μ₀ + G ^ 2 * ∫ y in K', g₁ (φ.symm y) ∂μ₀) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K') fun y hy => by
      have h6 (i : Fin n) : dirDeriv e w i y = 0 :=
        DiracUniqueContinuation.dirDeriv_eq_zero_of_eqOn_const e hK'.isClosed.isOpen_compl (c := 0)
          (fun z hz => hw0 z hz) hy i
      simp [DiracUniqueContinuation.Splitting.along, DiracUniqueContinuation.Splitting.tang, h6],
      ← integral_const_mul, ← integral_add i₂ (i₁.const_mul _), ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
      ((i₂.add (i₁.const_mul _)).const_mul _) ?_
    filter_upwards [ae_restrict_mem hK'.measurableSet] with y hy
    have hyΩ := hrΩ hy
    have hyK : φ.symm y ∈ K := ⟨y, hy, rfl⟩
    have h6 : P.along w y + P.tang w y = DiracUniqueContinuation.normalizer β v₀ e t' y
        (ContinuousLinearMap.adjoint (γ 0)
          (∑ j, γ j (frameDeriv (T.gauge k) j (F.read k u) (φ.symm y)))) := by
      rw [hβ'.along_add_tang, ← hβu (F.read k u) y (hsub₁ hyΩ.1)
        ((hru.contMDiffAt ((T.isOpen_source k).mem_nhds hyΩ.1.2.1)).mdifferentiableAt (by simp))]
      have h7 : w =ᶠ[𝓝 y] F.read k u ∘ φ.symm := by
        filter_upwards [hΩ.mem_nhds hyΩ] with z hz using hwr hz
      simp only [dirDeriv, h7.fderiv_eq]
      rfl
    have h7 := norm_sum_frameDeriv_le hF (hKk hyK) (hu.isDiffAt (φ.symm y))
    have h8 : ‖P.along w y + P.tang w y‖ ≤ B * (‖Du (φ.symm y)‖ + G * ‖u (φ.symm y)‖) := by
      rw [h6]
      refine ((DiracUniqueContinuation.normalizer β v₀ e t' y).le_of_opNorm_le (hB y hy) _).trans
        (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hB y hy)))
      rw [← hγ.norm_map 0, hγ.apply_adjoint_apply]
      exact h7.trans (add_le_add_right (mul_le_mul_of_nonneg_right (hG _ hyK) (norm_nonneg _)) _)
    have h9 := pow_le_pow_left₀ (norm_nonneg _) h8 2
    have h10 : (B * (‖Du (φ.symm y)‖ + G * ‖u (φ.symm y)‖)) ^ 2 ≤
        2 * B ^ 2 * (‖Du (φ.symm y)‖ ^ 2 + G ^ 2 * ‖u (φ.symm y)‖ ^ 2) := by
      have h11 := mul_le_mul_of_nonneg_left (add_sq_le (a := ‖Du (φ.symm y)‖)
        (b := G * ‖u (φ.symm y)‖)) (sq_nonneg B)
      rw [mul_pow]
      linarith
    refine (mul_le_mul_of_nonneg_left (h9.trans h10) (Real.exp_pos _).le).trans_eq ?_
    show Real.exp (l * (t (φ.symm y) - b) ^ 2) * _ = _
    simp only [g₁, g₂]
    ring
  change l * ∫ y, Real.exp (l * (t' y - b) ^ 2) * ‖w y‖ ^ 2 ∂μ₀ ≤ 8 * ∫ y,
    Real.exp (l * (t' y - b) ^ 2) * ‖P.along w y + P.tang w y‖ ^ 2 ∂μ₀ at h1
  rw [h4] at h1
  simp only [norm_neckWeight_smul_sq]
  have h6 : 0 ≤ ∫ y in K', g₁ (φ.symm y) ∂μ₀ := integral_nonneg fun y => by positivity
  have h7 : 32 * B ^ 2 * G ^ 2 ≤ l := (le_max_right _ _).trans hl
  have hl0 : 0 ≤ l := le_trans (by positivity) h7
  have h8 := h1.trans (mul_le_mul_of_nonneg_left h5 (by norm_num))
  have h9 := mul_le_mul_of_nonneg_right h7 h6
  have h10 : l * ∫ y in K', g₁ (φ.symm y) ∂μ₀ ≤ 32 * B ^ 2 * ∫ y in K', g₂ (φ.symm y) ∂μ₀ := by
    linarith
  have h11 := mul_le_mul_of_nonneg_left h10 hD.le
  have h12 := mul_le_mul_of_nonneg_left h2 hl0
  have h13 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 32 * B ^ 2 * D)
  linarith

end FurtherProofs.InstantonKnot
