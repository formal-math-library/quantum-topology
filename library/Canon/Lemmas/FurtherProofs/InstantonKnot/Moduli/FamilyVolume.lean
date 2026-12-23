/-
The volume of the space of solutions of a family of equations on a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyVelocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FrameConditions

/-!
# The volume of the solutions of a family on a closed four-manifold

Let the solutions of a family of metrics and perturbations on a closed four-manifold have positive
parametrisations.  These parametrise the solutions up to gauge equivalence, and so these have a
volume.

## Main results

* `FurtherProofs.InstantonKnot.Family.Signs.IsPositiveFamily.isOrbitChart`
* `FurtherProofs.InstantonKnot.Family.lindelofSpace_orbitSpace`: countable subcovers.
* `FurtherProofs.InstantonKnot.Family.isVolume_volume`
-/

open scoped Manifold ContDiff NNReal ENNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Function Module Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The inner products of the values of a continuous family of maps. -/
private theorem continuous_bilinearComp {Z X V : Type*} [TopologicalSpace Z] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : Z → X →L[ℝ] V}
    (hm : Continuous m) : Continuous fun z => (innerSL ℝ).bilinearComp (m z) (m z) := by
  have h1 : Continuous fun z => ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) ∘L m z).flip :=
    (ContinuousLinearMap.flipₗᵢ ℝ X V ℝ).continuous.comp (continuous_const.clm_comp hm)
  exact (ContinuousLinearMap.flipₗᵢ ℝ X X ℝ).continuous.comp (h1.clm_comp hm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} {K : Set (Λ × (M → FormSpace))} {k : ℕ}

namespace Family

open Problem.SolutionSpace

section Smooth

variable {V : Set (EuclideanSpace ℝ (Fin k))}
  {γ : EuclideanSpace ℝ (Fin k) → (P.problem fun _ _ => ()).SolutionSpace K}
  {s : EuclideanSpace ℝ (Fin k)} (hV : IsOpen V)
  (hf : F.forms.IsSmoothFamily V fun s => (γ s).field)
  (hp : ContDiffOn ℝ ∞ (fun s => (γ s).parameter) V)
include hV hf hp

omit [FiniteDimensional ℝ Λ] in
/-- Speeds of smooth families. -/
private theorem exists_edist_le (hs : s ∈ V) :
    ∃ D : ℝ≥0, ∀ᶠ u in 𝓝 s, edist (γ u) (γ s) ≤ D * edist u s := by
  obtain ⟨D, S, hS, h⟩ := locallyLipschitzOn hV hf hp hs
  rw [hV.nhdsWithin_eq hs] at hS
  exact ⟨D, mem_of_superset hS fun u hu => h hu (mem_of_mem_nhds hS)⟩

/-- **The derivative of the coordinates** at a solution of a smooth family. -/
theorem hasFDerivAt_coordinates (hs : s ∈ V) :
    HasFDerivAt (fun u => Problem.coordinates k (γ s) (γ u))
      (innerCoordinates (P.frameVector k ((γ s).parameter, (γ s).field)) ∘L
        P.pairMap (γ s).parameter ∘L Problem.SolutionSpace.velocity γ s) s := by
  obtain ⟨-, h1, -⟩ := exists_velocity_eq hV hf hp hs
  obtain ⟨D, hD⟩ := exists_edist_le hV hf hp hs
  refine ((innerCoordinates (P.frameVector k ((γ s).parameter, (γ s).field)) ∘L
    P.pairMap (γ s).parameter).hasFDerivAt.comp s
      (h1.sub_const ((γ s).parameter, 0))).congr_of_eventuallyEq (hD.mono fun u hu => ?_)
  have h2 : edist (γ s) (γ u) ≠ ⊤ := by
    rw [edist_comm]
    exact (hu.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (edist_lt_top u s))).ne
  refine (P.coordinates_eq h2 k).trans (congrArg (fun v => innerCoordinates _ (P.pairMap _ v)) ?_)
  exact Prod.ext rfl (sub_zero _).symm

omit [FiniteDimensional ℝ Λ] in
private theorem continuousOn_velocity : ContinuousOn (Problem.SolutionSpace.velocity γ) V := by
  obtain ⟨j, hj, -, h2⟩ := exists_isTranslate hV hf 0
  have hx : ContDiffOn ℝ ∞ (fun u => ((γ u).parameter, j u)) V := hp.prodMk hj
  refine (continuousOn_const (c := valueMap F Λ) |>.clm_comp
    (hx.continuousOn_fderiv_of_isOpen hV (by simp))).congr fun u hu => ?_
  have h3 := ((hx.contDiffAt (hV.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  refine HasFDerivAt.fderiv ((h3.fst.prodMk (F.imaginaryForms.jetValue.hasFDerivAt.comp u
    (h3.snd.sub_const (j u)))).congr_of_eventuallyEq ?_)
  filter_upwards [hV.mem_nhds hu] with w hw
  exact Prod.ext rfl (Theory.IsTranslate.difference_eq (h2 u hu) (h2 w hw))

variable {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
include hC

/-- The linearised equations at the solutions of a family. -/
private theorem continuousOn_linearEquation :
    ContinuousOn (fun u => P.linearEquation ((γ u).parameter, (γ u).field)) V := fun s hs => by
  obtain ⟨j, hj, h1, h2⟩ := exists_isTranslate hV hf s
  obtain ⟨Ψ, hΨ, hΨ'⟩ := P.exists_isSliceMap
    (F.theory.isCondition_of_contDiff (contDiff_const (c := ()))) (γ s).isSolution.isField (by
      rw [(γ s).isSolution.equation_eq_zero]
      exact .zero) hC
  have h3 : P.linearEquation ((γ s).parameter, (γ s).field) = fderiv ℝ Ψ 0 :=
    (isLinearization (γ s).isSolution.isField hΨ'
      (hΨ.differentiable two_ne_zero 0)).linearization_eq
  have h4 : ((γ s).parameter - (γ s).parameter, j s) = 0 := by
    have h3 : (fun x => imaginaryPart ((γ s).field x - (γ s).field x)) = 0 :=
      funext fun x => by rw [sub_self, map_zero, Pi.zero_apply]
    exact Prod.ext (sub_self _) (Subtype.ext ((h3 ▸ h1 s hs).eq .zero))
  have h5 : Tendsto (fun u => ((γ u).parameter - (γ s).parameter, j u)) (𝓝 s) (𝓝 0) := h4 ▸
    (((hp.sub contDiffOn_const).prodMk hj).contDiffAt (hV.mem_nhds hs)).continuousAt.tendsto
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, h3]
  intro N hN
  rw [mem_map]
  filter_upwards [hV.mem_nhds hs, h5.eventually (hΨ'.eventually_linearization_mem
    (hΨ.of_le one_le_two) P.isSmoothFamily_metric P.isCompact_core (fun l _ => P.metric_eq_one l)
      (γ s).isSolution.isField.1.1 hC hN)] with u hu h6
  obtain ⟨w, hw, hwu⟩ := h2 u hu
  refine h6 w _ hw ?_
  exact (congrArg ((P.problem fun _ _ => ()).IsLinearization · (P.linearEquation
    ((γ u).parameter, (γ u).field))) hwu).mp (isLinearization_of_isSolution hC (γ u).isSolution)

/-- **The density of the volume** in a smooth family of solutions is continuous. -/
private theorem continuousOn_orbitDensity
    (hreg : ∀ s ∈ V, P.IsRegularPair k ((γ s).parameter, (γ s).field)) :
    ContinuousOn (orbitDensity (Problem.coordinates k) γ) V := by
  let v := valueMap F Λ
  let Z (u : V) := ((γ u).parameter, (γ u).field)
  have hv : Injective v := injective_id.prodMap F.imaginaryForms.injective_jetValue
  have hL : Continuous fun u : V => P.linearEquation (Z u) :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_linearEquation hV hf hp hC)
  have hp' : Continuous fun u : V => (γ u).parameter :=
    continuousOn_iff_continuous_domRestrict.1 hp.continuousOn
  have hm : Continuous fun u : V => P.pairMap (Z u).1 ∘L v :=
    (P.continuous_pairMap.comp hp').clm_comp continuous_const
  refine continuousOn_iff_continuous_domRestrict.2 (continuous_iff_continuousAt.2 fun s => ?_)
  have := (hreg s s.2).finiteDimensional
  obtain ⟨N, hN, e, he, heN⟩ := exists_continuousOn_orthonormal_ker hL (continuous_bilinearComp hm)
    (fun u a b => real_inner_comm (P.pairMap (Z u).1 (v b)) (P.pairMap (Z u).1 (v a)))
    (fun u a _ ha => (real_inner_self_pos (x := P.pairMap (Z u).1 (v a))).2 fun h =>
      ha (hv (P.injective_pairMap _ (by rw [h, map_zero, map_zero]))))
    (hreg s s.2).surjective (hreg s s.2).finrank_eq
  let f (u : V) (i : Fin k) := P.pairMap (Z u).1 (v (e u i))
  have h1 (u : V) (hu : u ∈ N) : orbitDensity (Problem.coordinates k) γ u =
      |(innerCoordinates (f u) ∘L P.pairMap (Z u).1 ∘L
        Problem.SolutionSpace.velocity γ u).det| := by
    have h2 : Submodule.span ℝ (range (P.frameVector k (Z u))) =
        Submodule.span ℝ (range (f u)) := by
      rw [(hreg u u.2).span_frameVector hC (γ u).isSolution, ← (heN u hu).1, Submodule.map_span,
        ← range_comp]
      rfl
    obtain ⟨R, hR⟩ := exists_isometry_inner_eq
      ((hreg u u.2).orthonormal hC (γ u).isSolution) (orthonormal_iff_ite.2 (heN u hu).2) h2
    have h3 : (innerCoordinates (P.frameVector k (Z u)) ∘L P.pairMap (Z u).1 ∘L
        Problem.SolutionSpace.velocity γ u).toLinearMap = R.toLinearEquiv.toLinearMap ∘ₗ
          (innerCoordinates (f u) ∘L P.pairMap (Z u).1 ∘L
            Problem.SolutionSpace.velocity γ u).toLinearMap :=
      LinearMap.ext fun w => (innerCoordinates_apply _ _).trans
        ((hR _).trans (congrArg R (innerCoordinates_apply _ _).symm))
    rw [orbitDensity, (hasFDerivAt_coordinates hV hf hp u.2).fderiv]
    refine (congrArg (fun A => |LinearMap.det A|) h3).trans ?_
    rw [LinearMap.det_comp, abs_mul, ← LinearMap.normDet_eq_abs_det]
    exact (congrArg (· * _) R.toLinearIsometry.normDet_eq_one).trans (one_mul _)
  have h2 : ContinuousAt f s := continuousAt_pi.2 fun i =>
    hm.continuousAt.clm_apply (continuousAt_pi.1 (he.continuousAt hN) i)
  have h3 : Continuous fun u : V => Problem.SolutionSpace.velocity γ u :=
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_velocity hV hf hp)
  have h4 : ContinuousAt (fun u : V =>
      |(innerCoordinates (f u) ∘L P.pairMap (Z u).1 ∘L
        Problem.SolutionSpace.velocity γ u).det|) s :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((continuous_innerCoordinates.continuousAt.comp h2).clm_comp
        ((P.continuous_pairMap.comp hp').clm_comp h3).continuousAt)).abs
  exact h4.congr (mem_of_superset hN fun u hu => (h1 u hu).symm)

end Smooth

variable [(P.problem fun _ _ => ()).IsInvariant K] {S : Set (M → FormSpace)} {o : P.Signs S}

/-- **Positive families** parametrise the solutions up to gauge equivalence. -/
theorem Signs.IsPositiveFamily.isOrbitChart {V : Set (EuclideanSpace ℝ (Fin k))}
    {γ : EuclideanSpace ℝ (Fin k) → (P.problem fun _ _ => ()).SolutionSpace K}
    (h : o.IsPositiveFamily (EuclideanSpace.basisFun (Fin k) ℝ).toBasis V γ) :
    IsOrbitChart F.boundedGaugeGroup edist (Problem.coordinates k) V γ := by
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  have hw (s) (hs : s ∈ V) : (P.framedOperator ((γ s).parameter, (γ s).field) fun i =>
      Problem.SolutionSpace.velocity γ s (EuclideanSpace.single i 1)).IsInvertible := by
    simpa using h.isInvertible s hs
  have hreg (s) (hs : s ∈ V) := isRegularPair_of_isInvertible (hw s hs)
  refine ⟨h.isOpen, (locallyLipschitzOn h.isOpen h.isSmoothFamily
    h.contDiffOn_parameter).continuousOn, fun s hs t ht hst => ?_, fun s hs N hN => ?_,
    fun s hs => exists_edist_le h.isOpen h.isSmoothFamily h.contDiffOn_parameter hs,
    fun s hs => ?_, continuousOn_orbitDensity h.isOpen h.isSmoothFamily h.contDiffOn_parameter hC
      hreg⟩
  · exact congrArg Subtype.val (h.isOpenEmbedding.injective (a₁ := ⟨s, hs⟩) (a₂ := ⟨t, ht⟩)
      (OrbitSpace.mk_eq_iff.2 hst))
  · have h1 := h.isOpenEmbedding.isOpenMap.image_mem_nhds (x := ⟨s, hs⟩)
      (continuousAt_subtype_val.preimage_mem_nhds hN)
    have h2 : 𝓝 (OrbitSpace.mk (γ s) : OrbitSpace F.boundedGaugeGroup _) =
        map OrbitSpace.mk (𝓝 (γ s)) := (OrbitSpace.map_mk_nhds _).symm
    rw [domRestrict_apply, h2, mem_map] at h1
    filter_upwards [h1] with y ⟨t, ht, hty⟩
    exact ⟨t, ht, OrbitSpace.mk_eq_iff.1 hty⟩
  · exact ⟨ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _
      ((hreg s hs).det_ne_zero hC (γ s).isSolution (hw s hs)),
      hasFDerivAt_coordinates h.isOpen h.isSmoothFamily h.contDiffOn_parameter hs⟩

/-- On a closed manifold the orbits of the solutions have countable subcovers. -/
theorem lindelofSpace_orbitSpace :
    LindelofSpace (OrbitSpace F.boundedGaugeGroup ((P.problem fun _ _ => ()).SolutionSpace K)) := by
  have := secondCountableTopology (P := P.problem fun _ _ => ()) (K := K) 0
  let f (z : {z : (P.problem fun _ _ => ()).SolutionSpace K // T.IsNear z.field 0}) :
      OrbitSpace F.boundedGaugeGroup ((P.problem fun _ _ => ()).SolutionSpace K) :=
    OrbitSpace.mk z.1
  have hf : Surjective f := fun q => by
    obtain ⟨z, rfl⟩ := q.exists_mk_eq
    obtain ⟨hz, C, hC⟩ := z.isSolution.isField
    exact ⟨⟨z, by simpa using hz.1.memLp 2 (.of_compactSpace _), C, by simpa using hC⟩, rfl⟩
  refine isLindelof_univ_iff.1 ?_
  rw [← hf.range_eq, ← image_univ]
  exact isLindelof_univ.image (OrbitSpace.continuous_mk.comp continuous_subtype_val)

omit [T2Space M] [(P.problem fun _ _ => ()).IsInvariant K] in
/-- The differences of the coordinates of solutions with the same parameter. -/
private theorem coordinates_sub_apply {z y y' : (P.problem fun _ _ => ()).SolutionSpace K}
    (hy : edist y z ≠ ⊤) (hy' : edist y' z ≠ ⊤) (h : y.parameter = y'.parameter) (i : Fin k) :
    (Problem.coordinates k z y - Problem.coordinates k z y') i =
      ⟪P.spaces.embedding z.parameter (F.imaginaryForms.jetValue (jetMap F Λ
          ((P.problem fun _ _ => ()).frameAt (z.parameter, z.field) k i)).2),
        P.spaces.embedding z.parameter (F.theory.difference z.field y.field -
          F.theory.difference z.field y'.field)⟫ := by
  rw [edist_comm] at hy hy'
  rw [P.coordinates_eq hy, P.coordinates_eq hy', ← map_sub, ← map_sub, Prod.mk_sub_mk, h, sub_self,
    innerCoordinates_apply]
  refine (congrArg (· + _) (?_ : ⟪toEuclidean _, toEuclidean (0 : Λ)⟫ = (0 : ℝ))).trans (zero_add _)
  rw [map_zero, inner_zero_right]

/-- To first order the products with the kernel of the linearised equation are constant on
orbits. -/
private theorem eventually_abs_inner_le (z : (P.problem fun _ _ => ()).SolutionSpace K) {D : ℝ≥0}
    (hD : F.HasGap z.field D) {y : Λ × F.imaginaryForms.jets}
    (hy : P.linearEquation (z.parameter, z.field) y = 0) {c : ℝ≥0} (hc : 0 < c) :
    ∀ᶠ p in 𝓝 (z, z), (∃ g : F.boundedGaugeGroup, g • p.1 = p.2) →
      ENNReal.ofReal |⟪P.spaces.embedding z.parameter (F.imaginaryForms.jetValue y.2),
        P.spaces.embedding z.parameter (F.theory.difference z.field p.1.field -
          F.theory.difference z.field p.2.field)⟫| ≤ c * (edist p.1 z + edist p.2 z) := by
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  have hχ : T.IsSlowCutoff fun _ _ => 1 :=
    ⟨fun _ => contMDiff_const, fun _ => .of_compactSpace _, fun _ _ => by simp,
      fun _ => tendsto_const_nhds, fun i => by
        have h1 : frameDeriv T.frame i (fun _ : M => (1 : ℝ)) = 0 :=
          funext fun _ => frameDeriv_fun_const ..
        simp [h1]⟩
  have hterm (l : Λ) (B : M → FormSpace) (hB : F.IsConnection B) (x : M) :
      (P.problem fun _ _ => ()).term l B x 0 = 0 := by
    obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation l
    exact (congrArg (· 0) (congrFun (congrFun hQ B) x)).symm.trans (Q.apply_zero x hB)
  exact eventually_inner_le (P := P.problem fun _ _ => ()) P.isSmoothFamily_metric P.isCompact_core
    (fun l _ => P.metric_eq_one l) hχ hterm z hD (isLinearization_of_isSolution hC z.isSolution) hy
      hc

/-- **To first order** the coordinates are constant on orbits. -/
private theorem eventually_norm_coordinates_le (z : (P.problem fun _ _ => ()).SolutionSpace K)
    (hreg : P.IsRegularPair k (z.parameter, z.field)) {D : ℝ≥0} (hD : F.HasGap z.field D)
    {c : ℝ≥0} (hc : 0 < c) :
    ∀ᶠ p in 𝓝 (z, z), (∃ g : F.boundedGaugeGroup, g • p.1 = p.2) →
      ENNReal.ofReal ‖Problem.coordinates k z p.1 - Problem.coordinates k z p.2‖ ≤
        c * (edist p.1 z + edist p.2 z) := by
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  have h1 (i : Fin k) := eventually_abs_inner_le z hD
    ((hreg.span_jetMap hC z.isSolution).le (Submodule.subset_span (mem_range_self i)))
      (c := c / (k + 1)) (by positivity)
  have h2 : ∀ᶠ y in 𝓝 z, edist y z < ⊤ := Metric.eball_mem_nhds z ENNReal.zero_lt_top
  filter_upwards [eventually_all.2 h1, h2.prod_nhds h2] with p h1 h2 hp
  have h3 (x : EuclideanSpace ℝ (Fin k)) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr x]
    exact norm_sum_le_of_le _ fun i _ => by simp [norm_smul]
  refine (ENNReal.ofReal_le_ofReal (h3 _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  refine (Finset.sum_le_card_nsmul _ _ ((c / (k + 1) : ℝ≥0) * (edist p.1 z + edist p.2 z))
    fun i _ => ?_).trans ?_
  · refine le_of_eq_of_le (congrArg (fun a => ENNReal.ofReal |a|) ?_) (h1 i hp)
    exact coordinates_sub_apply h2.1.ne h2.2.ne (exists_smul_eq_iff.1 hp).1 i
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ENNReal.coe_le_coe, mul_div_left_comm]
    exact mul_le_of_le_one_right' (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one)
      (by positivity))

/-- **The volume exists.** -/
theorem isVolume_volume
    (h : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, ∃ V γ,
      o.IsPositiveFamily (EuclideanSpace.basisFun (Fin k) ℝ).toBasis V γ ∧ ∃ s ∈ V, γ s = z)
    (hgap : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, ∃ D, F.HasGap z.field D) :
    SFinite ((P.problem fun _ _ => ()).volume K k) ∧
      Problem.IsVolume k ((P.problem fun _ _ => ()).volume K k) := by
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  have := lindelofSpace_orbitSpace (P := P) (K := K)
  have hreg (z : (P.problem fun _ _ => ()).SolutionSpace K) :
      P.IsRegularPair k (z.parameter, z.field) := by
    obtain ⟨V, γ, h1, s, hs, rfl⟩ := h z
    exact isRegularPair_of_isInvertible (h1.isInvertible s hs)
  have h1 : ∃ μ : Measure (OrbitSpace F.boundedGaugeGroup
      ((P.problem fun _ _ => ()).SolutionSpace K)), SFinite μ ∧ Problem.IsVolume k μ :=
    exists_measure_orbitSpace (σ := edist) (fun g y y' => edist_smul_left g y y')
      (exists_coordinates_smul_eq hC hreg)
      (fun z c hc => (hgap z).elim fun D hD => eventually_norm_coordinates_le z (hreg z) hD hc)
      fun z => by
        obtain ⟨V, γ, h1, h2⟩ := h z
        exact ⟨V, γ, h1.isOrbitChart, h2⟩
  rw [Problem.volume, dif_pos h1]
  exact h1.choose_spec

end Family

end FurtherProofs.InstantonKnot
