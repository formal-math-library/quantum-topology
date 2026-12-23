/-
Integrals of smooth families of sections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Partition

/-!
# Integrals of smooth families over an orbifold

Let `f (z, x)` be a smooth function of a parameter `z` in an open set of a finite-dimensional space
and of a point `x` of an orbifold, which vanishes for `x` outside a compact set.  Then its integral
over the orbifold is a smooth function of `z`, which is differentiated under the integral sign.
This applies to the inner products of a smooth family of sections with a section of compact support.

## Main results

* `FurtherProofs.Orbifold.fderiv_integral_of_compact`,
  `FurtherProofs.Orbifold.contDiffOn_integral_of_compact`: integrals of functions.
* `FurtherProofs.Orbifold.MetricBundle.IsSmoothFamily.fderiv_integral_inner`,
  `FurtherProofs.Orbifold.MetricBundle.IsSmoothFamily.contDiffOn_integral_inner`: integrals of
  inner products.
-/

open Set MeasureTheory Filter ParametricManifoldIntegral
open scoped Topology ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Functions

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {X : Type*} {W : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set P} {K : Set X} {f : P × X → W} {p : P}

/-- The derivative in the parameter has the same support. -/
private theorem fderiv_eq_zero_of_notMem (h0 : ∀ p, ∀ x ∉ K, f (p, x) = 0) {x : X} (hx : x ∉ K) :
    fderiv ℝ (fun q => f (q, x)) p = 0 := by
  rw [show (fun q => f (q, x)) = fun _ => 0 from funext fun q => h0 q x hx, fderiv_fun_const]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [OrbifoldSpace I X]

omit [NormedSpace ℝ P] in
/-- Functions over the orbifold are continuous if they are so over the manifold. -/
private theorem continuousOn_of_comp_proj {Z : Type*} [TopologicalSpace Z] {g : P × X → Z}
    (hU : IsOpen U) (h : ContinuousOn (fun z : P × Cover I X => g (z.1, proj z.2)) (U ×ˢ univ)) :
    ContinuousOn g (U ×ˢ univ) := by
  rintro ⟨q, x⟩ hx
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨y, rfl⟩ := (isOpenQuotientMap_proj I X).surjective x
  exact ((IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_proj I X)).continuousAt_comp_iff
    (x := (q, y))).1 (h.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hx.1, mem_univ y⟩))

private theorem contDiffOn_param (hf : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, W) ∞
      (fun z : P × Cover I X => f (z.1, proj z.2)) (U ×ˢ univ)) (x : X) :
    ContDiffOn ℝ ∞ (fun q => f (q, x)) U := by
  obtain ⟨y, rfl⟩ := (isOpenQuotientMap_proj I X).surjective x
  exact contDiffOn_section hf y

private theorem continuousOn_fderiv (hU : IsOpen U) (hf : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, W) ∞
      (fun z : P × Cover I X => f (z.1, proj z.2)) (U ×ˢ univ)) :
    ContinuousOn (fun z : P × X => fderiv ℝ (fun q => f (q, z.2)) z.1) (U ×ˢ univ) :=
  continuousOn_of_comp_proj hU (contMDiffOn_fderiv hU hf).continuousOn

variable [FiniteDimensional ℝ P] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

set_option maxSynthPendingDepth 3 in
/-- **Differentiation under the integral sign.** -/
theorem hasFDerivAt_integral_of_compact (hU : IsOpen U) (hf : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, W) ∞
      (fun z : P × Cover I X => f (z.1, proj z.2)) (U ×ˢ univ)) (hK : IsCompact K)
    (h0 : ∀ p, ∀ x ∉ K, f (p, x) = 0) (hp : p ∈ U) :
    HasFDerivAt (fun q => ∫ x, f (q, x) ∂μ) (∫ x, fderiv ℝ (fun q => f (q, x)) p ∂μ) p := by
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hp)
  have hd := continuousOn_fderiv hU hf
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p ε).prod hK).exists_bound_of_continuousOn
    (hd.mono (prod_mono hball (subset_univ _)))
  have hsec (q : P) (hq : q ∈ U) : Integrable (fun x => f (q, x)) μ :=
    ((continuousOn_of_comp_proj hU hf.continuousOn).comp_continuous (Continuous.prodMk_right q)
      fun x => ⟨hq, mem_univ x⟩).integrable_of_hasCompactSupport (HasCompactSupport.intro hK (h0 q))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun q x => fderiv ℝ (fun q => f (q, x)) q) (bound := K.indicator fun _ => C)
    (Metric.closedBall_mem_nhds p hε) ?_ (hsec p hp) ?_ ?_ ?_ ?_
  · filter_upwards [hU.mem_nhds hp] with q hq
    exact (hsec q hq).aestronglyMeasurable
  · exact ((hd.comp_continuous (Continuous.prodMk_right p)
      fun x => ⟨hp, mem_univ x⟩).integrable_of_hasCompactSupport (HasCompactSupport.intro hK
        fun x hx => fderiv_eq_zero_of_notMem h0 hx)).aestronglyMeasurable
  · refine Eventually.of_forall fun x q hq => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact hC (q, x) ⟨hq, hx⟩
    · rw [indicator_of_notMem hx, fderiv_eq_zero_of_notMem h0 hx, norm_zero]
  · exact (integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const (hK.measure_lt_top.ne) (by simp))
  · exact Eventually.of_forall fun x q hq =>
      (((contDiffOn_param hf x).differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hball hq))).hasFDerivAt

set_option maxSynthPendingDepth 3 in
/-- The derivative in a direction is the integral of the derivative in that direction. -/
theorem fderiv_integral_of_compact [CompleteSpace W] (hU : IsOpen U)
    (hf : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, W) ∞ (fun z : P × Cover I X => f (z.1, proj z.2))
      (U ×ˢ univ)) (hK : IsCompact K) (h0 : ∀ p, ∀ x ∉ K, f (p, x) = 0) (hp : p ∈ U) (v : P) :
    fderiv ℝ (fun q => ∫ x, f (q, x) ∂μ) p v = ∫ x, fderiv ℝ (fun q => f (q, x)) p v ∂μ := by
  rw [(hasFDerivAt_integral_of_compact hU hf hK h0 hp).fderiv, ContinuousLinearMap.integral_apply]
  exact ((continuousOn_fderiv hU hf).comp_continuous (Continuous.prodMk_right p)
    fun x => ⟨hp, mem_univ x⟩).integrable_of_hasCompactSupport (HasCompactSupport.intro hK
      fun x hx => fderiv_eq_zero_of_notMem h0 hx)

set_option maxSynthPendingDepth 3 in
/-- **Smoothness of a parametric integral.** -/
theorem contDiffOn_integral_of_compact [CompleteSpace W] (hU : IsOpen U)
    (hf : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, W) ∞ (fun z : P × Cover I X => f (z.1, proj z.2))
      (U ×ˢ univ)) (hK : IsCompact K) (h0 : ∀ p, ∀ x ∉ K, f (p, x) = 0) :
    ContDiffOn ℝ ∞ (fun q => ∫ x, f (q, x) ∂μ) U := by
  rw [contDiffOn_infty]
  intro m
  induction m generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun q hq => (hasFDerivAt_integral_of_compact hU hf hK h0
      hq).continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun q hq => (hasFDerivAt_integral_of_compact hU hf hK h0
      hq).differentiableAt.differentiableWithinAt, fun h => absurd h (by simp),
      contDiffOn_clm_apply.2 fun v => ?_⟩
    exact (ih (f := fun z => fderiv ℝ (fun q => f (q, z.2)) z.1 v)
      ((contMDiffOn_fderiv hU hf).clm_apply contMDiffOn_const) fun q x hx => by
        rw [fderiv_eq_zero_of_notMem h0 hx]; rfl).congr fun q hq =>
        fderiv_integral_of_compact hU hf hK h0 hq v

end Functions

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {U : Set P} {p : P} {c : P → X → V} {b : X → V}

/-- Families of sections of a trivial bundle. -/
theorem isSmoothFamily_trivial : (trivial T V).IsSmoothFamily U c ↔ ContMDiffOn (𝓘(ℝ, P).prod I)
    𝓘(ℝ, V) ∞ (fun z : P × Cover I X => c z.1 (proj z.2)) (U ×ˢ univ) :=
  InstantonKnot.MetricBundle.isSmoothFamily_trivial

/-- The derivative of a pairing of two families at a point. -/
theorem IsSmoothFamily.fderiv_pairing {V' V'' : Type*} [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] {F' : MetricBundle T V'} {d : P → X → V'}
    (hU : IsOpen U) (hc : F.IsSmoothFamily U c) (hd : F'.IsSmoothFamily U d) (hp : p ∈ U)
    (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') (v : P) (x : X) :
    _root_.fderiv ℝ (fun q => B (c q x) (d q x)) p v =
      B (_root_.fderiv ℝ (fun q => c q x) p v) (d p x) +
        B (c p x) (_root_.fderiv ℝ (fun q => d q x) p v) := by
  have h := B.toContinuousBilinearMap.fderiv_of_bilinear
    (((hc.contDiffOn x).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
    (((hd.contDiffOn x).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
  exact (congrArg (· v) h).trans (add_comm _ _)

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] [FiniteDimensional ℝ V]

/-- The inner product of smooth sections is integrable if one of them has compact support. -/
theorem IsSmooth.integrable_inner (hb : F.IsSmooth b) (hs : HasCompactSupport b) {c : X → V}
    (hc : F.IsSmooth c) : Integrable (fun x => ⟪b x, c x⟫) T.volume :=
  (hb.contMDiff_inner hc).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hs fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left])

namespace IsSmoothFamily

variable [FiniteDimensional ℝ P]

/-- **The derivative of the integral of the inner products** with a fixed section. -/
theorem fderiv_integral_inner (hU : IsOpen U) (hc : F.IsSmoothFamily U c) (hb : F.IsSmooth b)
    (hs : HasCompactSupport b) (hp : p ∈ U) (v : P) :
    _root_.fderiv ℝ (fun q => ∫ x, ⟪b x, c q x⟫ ∂T.volume) p v =
      ∫ x, ⟪b x, _root_.fderiv ℝ (fun q => c q x) p v⟫ ∂T.volume := by
  have h := isSmoothFamily_trivial.1
    (F.isParallelPairing_inner.isSmoothFamily (hb.isSmoothFamily (U := U)) hc)
  refine (fderiv_integral_of_compact (f := fun z => ⟪b z.2, c z.1 z.2⟫) hU h hs
    (fun q x hx => ?_) hp v).trans
    (integral_congr_ae (ae_of_all _ fun x => ?_))
  · simp [image_eq_zero_of_notMem_tsupport hx]
  · exact congrArg (· v) ((innerSL ℝ (b x)).hasFDerivAt.comp p
      (((hc.contDiffOn x).contDiffAt (hU.mem_nhds hp)).differentiableAt
        (by simp)).hasFDerivAt).fderiv

/-- The integral of the inner products with a fixed section is a smooth function. -/
theorem contDiffOn_integral_inner (hU : IsOpen U) (hc : F.IsSmoothFamily U c) (hb : F.IsSmooth b)
    (hs : HasCompactSupport b) : ContDiffOn ℝ ∞ (fun q => ∫ x, ⟪b x, c q x⟫ ∂T.volume) U :=
  contDiffOn_integral_of_compact (f := fun z => ⟪b z.2, c z.1 z.2⟫) hU (isSmoothFamily_trivial.1
    (F.isParallelPairing_inner.isSmoothFamily (hb.isSmoothFamily (U := U)) hc)) hs
      fun q x hx => by simp [image_eq_zero_of_notMem_tsupport hx]

end IsSmoothFamily

end MetricBundle

end FurtherProofs.Orbifold
