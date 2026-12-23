/-
Operators along a path which depend on the values and the mean of a section.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchedPath

/-!
# Operators from values and means

Let `A a` and `B a` be linear maps which converge at both ends of a path.  Then the operators that
take a section `v` with the mean `w` to `A a v + B a w` are converging terms.  So they may occur in
the equations which orient monopoles, and the complex linear operators converge with them.

## Main definitions

* `FurtherTheory.valueTerm`: a linear map of the values, as an operator.
* `FurtherTheory.meanTerm`: the operator that takes a section to its mean.

## Main results

* `FurtherTheory.valueTerm_add_mem_convergingTerms`: the terms converge.
* `FurtherTheory.exists_haveOperators_one`: so do the complex linear operators.
-/

open Set Module Filter Topology UniformSpace Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs FurtherProofs.MonopoleKnot FurtherProofs.InstantonKnot
open SeibergWitten (direction)
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace BoundedContinuousFunction ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

universe v

namespace FurtherTheory

/-- **Smooth functions** of converging families. -/
theorem isConverging_comp {X Z : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : EReal → X} (hf : IsConverging f) {g : X → Z}
    (hg : ContDiff ℝ ∞ g) : IsConverging fun a => g (f a) where
  isBddSmooth j := by
    obtain ⟨L, hL, h⟩ := exists_isCompact_of_tendsto (hf.isBddSmooth 0).continuous
      hf.tendsto_atBot hf.tendsto_atTop
    refine isBddSmooth_comp (hf.isBddSmooth j) hg fun k => ?_
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn
      (hg.continuous_iteratedFDeriv (m := k) (mod_cast le_top)).continuousOn
    exact ⟨C, fun t => hC _ (h t)⟩
  tendsto_atBot := (hg.continuous.tendsto _).comp hf.tendsto_atBot
  tendsto_atTop := (hg.continuous.tendsto _).comp hf.tendsto_atTop

/-- Linear functions of converging families with values in the terms that have adjoints. -/
theorem linear_mem_convergingTerms {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {hT : SolvableOperator T} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {ℓ : W →ₗ[ℝ] End ℝ S} (hℓ : ∀ w, ℓ w ∈ adjointableTerms hT)
    {f : EReal → W} (hf : IsConverging f) : (fun a => ℓ (f a)) ∈ convergingTerms hT := by
  have h (a : EReal) : ℓ (f a) = ∑ i, ((finBasis ℝ W).coord i).toContinuousLinearMap (f a) •
      ℓ (finBasis ℝ W i) := by
    simp only [← map_smul, ← map_sum]
    exact congrArg ℓ ((finBasis ℝ W).sum_repr (f a)).symm
  rw [show (fun a => ℓ (f a)) = ∑ i, fun a =>
    ((finBasis ℝ W).coord i).toContinuousLinearMap (f a) • ℓ (finBasis ℝ W i) from
      funext fun a => (h a).trans (by simp)]
  exact sum_mem fun i _ => smul_mem_convergingTerms (hf.map _) (const_mem_convergingTerms (hℓ _))

/-- Linear functions of bounded paths with values in bounded operators extend to the completion. -/
theorem exists_extension_linear {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {hT : SolvableOperator T} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {ℓ : W →ₗ[ℝ] End ℝ S} (hℓ : ∀ w, IsBoundedTerm hT (ℓ w))
    (f : ℝ →ᵇ W) : ∃ B : ℝ →ᵇ (Completion S →L[ℝ] Completion S),
      ∀ t (v : S), B t (v : Completion S) = (ℓ (f t) v : Completion S) := by
  have hext {A A' : Completion S →L[ℝ] Completion S}
      (h : ∀ v : S, A (v : Completion S) = A' (v : Completion S)) : A = A' :=
    ContinuousLinearMap.ext fun x => by
      induction x using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih v => exact h v
  let L : W →ₗ[ℝ] Completion S →L[ℝ] Completion S :=
    { toFun := fun w => (hℓ w).extension
      map_add' := fun w w' => hext fun v => by simp [Completion.coe_add]
      map_smul' := fun c w => hext fun v => by simp [Completion.coe_smul] }
  exact ⟨L.toContinuousLinearMap.compLeftContinuousBounded ℝ f, fun t v =>
    (hℓ (f t)).extension_coe v⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The section with one value. -/
def constantSection : SpinorPair →ₗ[ℝ] FrameFields he SpinorPair where
  toFun p := .mk he (fun _ => p) contMDiff_const
  map_add' _ _ := FrameFields.ext' rfl
  map_smul' _ _ := FrameFields.ext' rfl

/-- A linear map of the values, as an operator on sections. -/
def valueTerm : (SpinorPair →L[ℝ] SpinorPair) →ₗ[ℝ] End ℝ (FrameFields he SpinorPair) where
  toFun A :=
    { toFun := fun v => .mk he (fun y => A (v y)) (A.contMDiff.comp v.contMDiff)
      map_add' := fun v w => FrameFields.ext' (funext fun y => map_add A (v y) (w y))
      map_smul' := fun c v => FrameFields.ext' (funext fun y => map_smul A c (v y)) }
  map_add' _ _ := LinearMap.ext fun _ => FrameFields.ext' rfl
  map_smul' _ _ := LinearMap.ext fun _ => FrameFields.ext' rfl

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The operator that takes a section to its mean. -/
def meanTerm : End ℝ (FrameFields he SpinorPair) :=
  ∑ i, (innerₛₗ ℝ (constantSection he (stdOrthonormalBasis ℝ SpinorPair i))).smulRight
    (constantSection he (stdOrthonormalBasis ℝ SpinorPair i))

variable {he}

/-- The value of the operator is the integral for the volume of the frame. -/
theorem meanTerm_apply (v : FrameFields he SpinorPair) :
    meanTerm he v = constantSection he (∫ y, v y ∂frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hv : Integrable ⇑v (frameVolume e) :=
    v.contMDiff.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [meanTerm, LinearMap.sum_apply,
    ← (stdOrthonormalBasis ℝ SpinorPair).sum_repr' (∫ y, v y ∂frameVolume e), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← integral_inner hv]
  rfl

variable {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {hT : SolvableOperator (freeOperator (he := he) hn)}

/-- The mean has an adjoint. -/
theorem meanTerm_mem_adjointableTerms : meanTerm he ∈ adjointableTerms hT :=
  sum_mem fun _ _ => smulRight_mem_adjointableTerms _ _

variable [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- The free operator of a frame is solvable. -/
theorem solvableOperator_of_frame : SolvableOperator (freeOperator (he := he) hn) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  exact solvableOperator_freeOperator hu hu0 hn

/-- Its smooth core are the sections. -/
theorem hasSmoothCore_of_frame : HasSmoothCore hT := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  exact hasSmoothCore_freeOperator hu hu0 hn hT

/-- Linear maps of the values have adjoints. -/
theorem valueTerm_mem_adjointableTerms (A : SpinorPair →L[ℝ] SpinorPair) :
    valueTerm he A ∈ adjointableTerms hT := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  exact fieldMul_mem_adjointableTerms (isJetScale_freeOperator hu hu0 hn hT) contMDiff_const

/-- **Terms in the values and the mean** converge with their coefficients. -/
theorem valueTerm_add_mem_convergingTerms {A B : EReal → SpinorPair →L[ℝ] SpinorPair}
    (hA : IsConverging A) (hB : IsConverging B) :
    (fun a => valueTerm he (A a) + valueTerm he (B a) * meanTerm he) ∈ convergingTerms hT :=
  add_mem (linear_mem_convergingTerms (valueTerm_mem_adjointableTerms hu hu0) hA)
    (mul_mem (linear_mem_convergingTerms (valueTerm_mem_adjointableTerms hu hu0) hB)
      (const_mem_convergingTerms meanTerm_mem_adjointableTerms))

/-- **The complex linear operators converge** with the operators of the points. -/
theorem exists_haveOperators_one {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {γ : EReal → BlownUp Y} {K : EReal → End ℝ (FrameFields he SpinorPair)}
    (hK : K ∈ convergingTerms hT) (h : HaveOperators q γ hn 0 K) :
    ∃ N ∈ convergingTerms hT, HaveOperators q γ hn 1 N := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  obtain ⟨J, hJ, hJJ, hJT, hI⟩ := exists_extendedI_eq hu hu0 hn hT
  have hJ' := const_mem_convergingTerms hJ
  refine ⟨_, add_mem hK ((convergingTerms hT).smul_mem (sub_mem hJ'
    ((convergingTerms hT).smul_mem (sub_mem (add_mem hK (mul_mem (mul_mem hJ' hK) hJ'))
      (mul_mem (const_mem_convergingTerms hJT) hJ')) (1 / 2 : ℝ))) (1 : ℝ)), fun a =>
        extendedSection_deformedHessian hn (fun w v hw => ?_) hI hJJ 1⟩
  have h1 := h a v
  rw [← hw, extendedSection.symm_apply_apply] at h1
  simpa [deformedHessian] using h1

end FurtherTheory
