/-
Coordinates of framed four-manifolds: fields, volume and operators of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Interior
import Canon.Lemmas.Analysis.DiracSystem.Inhomogeneous
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Local

/-!
# Coordinates of framed four-manifolds

Near each point of a framed four-manifold there are coordinates in a ball of `ℝ⁴` in which the frame
is a family of smooth fields and the volume of the ball is bounded by that of the frame.  So classes
of functions in `L^p` are read in coordinates, and equations of Dirac type become systems of Dirac
type.

## Main definitions

* `FurtherProofs.PropertyP.Interior.IsCoordinates e U X ψ`: coordinates of a framed manifold.

## Main results

* `FurtherProofs.PropertyP.Interior.exists_isCoordinates`: the coordinates.
* `FurtherProofs.PropertyP.Interior.exists_compLp`: composition on `L^p`.
* `FurtherProofs.PropertyP.Interior.IsFieldFrame.isDiracSystemOn`: the system of Dirac type.
-/

open MeasureTheory Module Filter Topology Metric Set Manifold DiracSystem
open scoped RealInnerProductSpace ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.PropertyP.Interior

/-- A property which holds almost everywhere holds almost everywhere after composition with a map
which carries one measure to a multiple of the other at most. -/
theorem ae_comp_of_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {ψ : α → β} (hψ : AEMeasurable ψ μ) {C : ℝ≥0} (h : μ.map ψ ≤ C • ν)
    {P : β → Prop} (hP : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (ψ x) :=
  ae_of_ae_map hψ (((Measure.absolutelyContinuous_of_le h).trans
    Measure.smul_absolutelyContinuous).ae_le hP)

/-- **Composition with a map** which carries one measure to a multiple of another at most, as an
operator between the spaces of classes. -/
theorem exists_compLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {ψ : α → β} (hψ : AEMeasurable ψ μ) {C : ℝ≥0} (h : μ.map ψ ≤ C • ν)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ T : Lp V p ν →L[ℝ] Lp V p μ, ∀ f, T f =ᵐ[μ] fun x => f (ψ x) := by
  have hm : ∀ f : Lp V p ν, MemLp f p (μ.map ψ) := fun f =>
    (Lp.memLp f).of_measure_le_smul ENNReal.coe_ne_top h
  have hc : ∀ f : Lp V p ν, MemLp (fun x => f (ψ x)) p μ := fun f => (hm f).comp_of_map hψ
  refine ⟨LinearMap.mkContinuous
    { toFun := fun f => (hc f).toLp
      map_add' := fun f g => Lp.ext ?_
      map_smul' := fun c f => Lp.ext ?_ } ((C : ℝ≥0∞) ^ (1 / p).toReal).toReal fun f => ?_,
    fun f => (hc f).coeFn_toLp⟩
  · filter_upwards [(hc (f + g)).coeFn_toLp, (hc f).coeFn_toLp, (hc g).coeFn_toLp,
      Lp.coeFn_add (hc f).toLp (hc g).toLp, ae_comp_of_map_le hψ h (Lp.coeFn_add f g)]
      with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
  · filter_upwards [(hc (c • f)).coeFn_toLp, (hc f).coeFn_toLp, Lp.coeFn_smul c (hc f).toLp,
      ae_comp_of_map_le hψ h (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply]
  · have h1 : eLpNorm (fun x => f (ψ x)) p μ ≤
        (C : ℝ≥0∞) ^ (1 / p).toReal • eLpNorm f p ν := by
      rw [← Function.comp_def, ← eLpNorm_map_measure (hm f).1 hψ]
      exact eLpNorm_le_of_measure_le_smul h
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top)
      (Lp.eLpNorm_ne_top f)) h1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin 4 → V →L[ℝ] W}
  {X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
  {U : Set (EuclideanSpace ℝ (Fin 4))}

/-- **The system of Dirac type** of an operator of Dirac type. -/
theorem IsFieldFrame.isDiracSystemOn (hγ : IsDiracSymbol γ) (hX : IsFieldFrame X U) :
    IsDiracSystemOn (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fieldCoeff γ X)
      (fun i k x => ∑ j, X j x i * X j x k) U where
  isOpen := hX.isOpen
  contDiffOn i := ContDiffOn.sum fun j _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hX.contDiffOn j)).smul
      contDiffOn_const
  contDiffOn_form i k := ContDiffOn.sum fun j _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hX.contDiffOn j)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn (hX.contDiffOn j))
  symm i k x _ := inner_fieldCoeff_add hγ i k x
  pos _ hx _ hp := hX.sum_inner_pos hx hp

/-- The system of Dirac type in terms of the operator. -/
theorem applySystem_fieldCoeff (v : EuclideanSpace ℝ (Fin 4) → V) (x : EuclideanSpace ℝ (Fin 4)) :
    applySystem (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fieldCoeff γ X) v x =
      ContinuousLinearMap.adjoint (γ 0) (fieldOperator γ X v x) := by
  rw [← sum_fieldCoeff_apply]
  simp [applySystem]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}

/-- Coordinates `ψ` on an open subset `U` of `ℝ⁴`, in which the frame `e` is given by the fields
`X`. -/
structure IsCoordinates (e : Fin 4 → (x : M) → TangentSpace I x)
    (U : Set (EuclideanSpace ℝ (Fin 4)))
    (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (ψ : EuclideanSpace ℝ (Fin 4) → M) : Prop where
  isFieldFrame : IsFieldFrame X U
  contMDiffOn : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ∞ ψ U
  mfderiv_eq : ∀ y ∈ U, ∀ j, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ y (X j y) = e j (ψ y)
  exists_map_le : ∃ C : ℝ≥0, (volume.restrict U).map ψ ≤ C • frameVolume e

omit [FiniteDimensional ℝ V] in
/-- Derivatives along the frame in coordinates. -/
theorem IsCoordinates.fderiv_comp {ψ : EuclideanSpace ℝ (Fin 4) → M}
    (h : IsCoordinates e U X ψ) {v : M → V} {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ U)
    (hv : MDifferentiableAt I 𝓘(ℝ, V) v (ψ y)) (j : Fin 4) :
    fderiv ℝ (v ∘ ψ) y (X j y) = frameDeriv e j v (ψ y) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ y :=
    (h.contMDiffOn.contMDiffAt (h.isFieldFrame.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [← mfderiv_eq_fderiv, mfderiv_comp y hv h1]
  exact congrArg (mfderiv I 𝓘(ℝ, V) v (ψ y)) (h.mfderiv_eq y hy j)

/-- **Coordinates near a point** `p` of an open set `O`, on a ball about the image of the point. -/
theorem exists_isCoordinates [BoundarylessManifold I M] [T2Space M]
    (he : IsLocalFrameOn I E ∞ e univ) {O : Set M} (hO : IsOpen O) {p : M} (hp : p ∈ O) :
    ∃ (θ : M → EuclideanSpace ℝ (Fin 4)) (R : ℝ)
      (X : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (ψ : EuclideanSpace ℝ (Fin 4) → M), 0 < R ∧ IsCoordinates e (ball (θ p) R) X ψ ∧
      MapsTo ψ (ball (θ p) R) O ∧ ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ θ p ∧
      ∀ᶠ x in 𝓝 p, ψ (θ x) = x := by
  set φ := extChartAt I p
  have hs := mem_extChartAt_source (I := I) p
  have hT := isOpen_extChartAt_target_of_boundaryless (I := I) p
  obtain ⟨b, -⟩ := exists_basis_chartVectorField he p (φ.map_source hs)
  obtain ⟨L⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (by rw [finrank_eq_card_basis b, finrank_euclideanSpace])
  have hTO : IsOpen (φ.target ∩ φ.symm ⁻¹' O) :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage hT hO
  set θ : M → EuclideanSpace ℝ (Fin 4) := fun x => L (φ x) with hθ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hTO.preimage L.symm.continuous) (θ p)
    (by
      show L.symm (L (φ p)) ∈ φ.target ∩ φ.symm ⁻¹' O
      rw [L.symm_apply_apply]
      exact ⟨φ.map_source hs, by rw [mem_preimage, φ.left_inv hs]; exact hp⟩)
  set R : ℝ := r / 2
  have hR : 0 < R := half_pos hr
  have hRr : closedBall (θ p) R ⊆ ball (θ p) r := closedBall_subset_ball (half_lt_self hr)
  have hRb : ∀ y ∈ ball (θ p) R, L.symm y ∈ φ.target ∩ φ.symm ⁻¹' O := fun y hy =>
    hball (hRr (ball_subset_closedBall hy))
  set ψ : EuclideanSpace ℝ (Fin 4) → M := φ.symm ∘ L.symm
  have hψ : ContinuousOn ψ (ball (θ p) r) := (continuousOn_extChartAt_symm p).comp
    L.symm.continuous.continuousOn fun y hy => (hball hy).1
  refine ⟨θ, R, fun j y => L (chartVectorField (e j) p (L.symm y)), ψ, hR,
    ⟨⟨isOpen_ball, fun j => ?_, fun y hy => ?_⟩, ?_, fun y hy j => ?_, ?_⟩,
    fun y hy => (hRb y hy).2, ?_, ?_⟩
  · exact L.contDiff.comp_contDiffOn ((contDiffOn_chartVectorField
      (contMDiff_totalSpace_of_isLocalFrameOn he j) p).comp L.symm.contDiff.contDiffOn
        fun y hy => (hRb y hy).1)
  · obtain ⟨b', hb', -⟩ := exists_basis_chartVectorField he p (hRb y hy).1
    have h1 : (fun j => L (chartVectorField (e j) p (L.symm y))) = L ∘ b' :=
      funext fun j => by rw [Function.comp_apply, hb']
    rw [h1]
    exact b'.linearIndependent.map' L.toLinearEquiv.toLinearMap L.toLinearEquiv.ker
  · exact (contMDiffOn_extChartAt_symm (n := ∞) p).comp L.symm.contDiff.contMDiff.contMDiffOn
      fun y hy => (hRb y hy).1
  · have h1 : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (L.symm y) :=
      (mdifferentiableOn_extChartAt_symm (I := I) (x := p)).mdifferentiableAt
        (hT.mem_nhds (hRb y hy).1)
    have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) L.symm y :=
      L.symm.differentiableAt.mdifferentiableAt
    rw [mfderiv_comp y h1 h2]
    have h3 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) L.symm y
        (L (chartVectorField (e j) p (L.symm y))) = chartVectorField (e j) p (L.symm y) := by
      rw [mfderiv_eq_fderiv, L.symm.fderiv]
      exact L.symm_apply_apply _
    exact (congrArg (mfderiv 𝓘(ℝ, E) I φ.symm (L.symm y)) h3).trans
      (mfderiv_extChartAt_symm_chartVectorField (e j) p (hRb y hy).1)
  · set S : Set M := ψ '' closedBall (θ p) R
    have hS : IsCompact S := (isCompact_closedBall _ _).image_of_continuousOn (hψ.mono hRr)
    have hSs : S ⊆ (chartAt H p).source := by
      rintro _ ⟨y, hy, rfl⟩
      rw [← extChartAt_source I]
      exact φ.map_target (hball (hRr hy)).1
    obtain ⟨C, hC⟩ :=
      SobolevEmbedding.exists_eLpNorm_chartExtend (V := ℝ) he p hS hSs ENNReal.one_ne_top
    set μ := (finBasis ℝ E).addHaar
    have hν : ((volume : Measure (EuclideanSpace ℝ (Fin 4))).map L.symm).IsAddHaarMeasure :=
      L.symm.isAddHaarMeasure_map volume
    obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, (volume : Measure (EuclideanSpace ℝ (Fin 4))).map L.symm = k • μ :=
      ⟨_, Measure.isAddLeftInvariant_eq_smul _ μ⟩
    refine ⟨k * C, Measure.le_iff.2 fun s hs => ?_⟩
    rw [Measure.map_apply_of_aemeasurable ((hψ.mono (ball_subset_closedBall.trans hRr)).aemeasurable
      measurableSet_ball) hs, Measure.restrict_apply' measurableSet_ball]
    have hm : MeasurableSet (S ∩ s) := hS.measurableSet.inter hs
    obtain ⟨h1, h2, -⟩ := hC ((S ∩ s).indicator fun _ => 1)
      (stronglyMeasurable_const.indicator hm).aestronglyMeasurable
      fun x hx => indicator_of_notMem (fun h => hx h.1) _
    set Q := SobolevEmbedding.chartExtend I p ((S ∩ s).indicator fun _ => (1 : ℝ))
    calc volume (ψ ⁻¹' s ∩ ball (θ p) R) ≤ volume (L.symm ⁻¹' {z | 1 ≤ ‖Q z‖ₑ}) := by
          refine measure_mono fun y hy => ?_
          have hm' : φ.symm (L.symm y) ∈ S ∩ s :=
            ⟨mem_image_of_mem ψ (ball_subset_closedBall hy.2), hy.1⟩
          have h3 : Q (L.symm y) = 1 :=
            (SobolevEmbedding.chartExtend_apply p _ (hRb y hy.2).1).trans (indicator_of_mem hm' _)
          show 1 ≤ ‖Q (L.symm y)‖ₑ
          simp [h3]
      _ = k * μ {z | 1 ≤ ‖Q z‖ₑ} :=
          (L.symm.toHomeomorph.toMeasurableEquiv.map_apply _).symm.trans
            (congrArg (fun m : Measure E => m {z | 1 ≤ ‖Q z‖ₑ}) hk)
      _ ≤ k * eLpNorm Q 1 μ := by
          gcongr
          have h3 := mul_meas_ge_le_lintegral₀ h1.enorm 1
          rwa [one_mul, ← eLpNorm_one_eq_lintegral_enorm] at h3
      _ ≤ k * (C * eLpNorm ((S ∩ s).indicator fun _ => (1 : ℝ)) 1 (frameVolume e)) := by gcongr
      _ ≤ (k * C : ℝ≥0) • frameVolume e s := by
          rw [eLpNorm_indicator_const hm one_ne_zero ENNReal.one_ne_top]
          simp only [enorm_one, one_mul, ENNReal.toReal_one, div_one, ENNReal.rpow_one]
          rw [← mul_assoc, ← ENNReal.coe_mul, ENNReal.smul_def, smul_eq_mul]
          gcongr
          exact inter_subset_right
  · exact L.contDiff.contMDiff.contMDiffAt.comp p contMDiffAt_extChartAt
  · filter_upwards [extChartAt_source_mem_nhds (I := I) p] with x hx
    simp [ψ, hθ, φ.left_inv hx]

end FurtherProofs.PropertyP.Interior
