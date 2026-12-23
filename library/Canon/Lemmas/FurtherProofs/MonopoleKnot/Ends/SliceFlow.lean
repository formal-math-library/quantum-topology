/-
The spectral flow between extended Hessians on the sections of a bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.OrderZero
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SliceBundles
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SliceHessian
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Flow

/-!
# The flow between extended Hessians

On a cylindrical end the linearised Seiberg-Witten equations are `d/dt + D`, where `D` is the
extended Hessian as an operator on the sections of the bundle of functions, one-forms and spinors
over the slice.  It is an operator of Dirac type plus a bounded part, and the spectral flow between
two of them is the flow between the pairs on the slice.

## Main definition

* `FurtherProofs.MonopoleKnot.slicePairSymbol`: the symbol of the extended Hessian.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isExtension_hessian`: the part of order zero.
* `FurtherProofs.MonopoleKnot.SliceDatum.boundedFlow_eq_of_isZeroPart`: the spectral flow is that
  between operators on the sections of a trivial bundle.
* `FurtherProofs.MonopoleKnot.SliceDatum.boundedFlow_eq_flow`: the spectral flow between extended
  Hessians.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed
open SpectralFlow (CompactResolvent)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The symbol of the extended Hessian on triples of a function, a one-form and a spinor. -/
def slicePairSymbol (i : Fin 3) : SlicePair →L[ℝ] SlicePair :=
  (slicePair.toContinuousLinearEquiv : PairSpace →L[ℝ] SlicePair) ∘L pairSymbol i.succ ∘L
    (slicePair.symm.toContinuousLinearEquiv : SlicePair →L[ℝ] PairSpace)

theorem slicePairSymbol_slicePair (i : Fin 3) (p : PairSpace) :
    slicePairSymbol i (slicePair p) = slicePair (pairSymbol i.succ p) :=
  congrArg (fun p => slicePair (pairSymbol i.succ p)) (slicePair.symm_apply_apply p)

/-- The symbol is skew. -/
theorem inner_slicePairSymbol (i : Fin 3) (p q : SlicePair) :
    ⟪slicePairSymbol i p, q⟫ = -⟪p, slicePairSymbol i q⟫ := by
  obtain ⟨p, rfl⟩ := slicePair.surjective p
  obtain ⟨q, rfl⟩ := slicePair.surjective q
  have h := isDiracSymbol_pairSymbol.inner_add_inner i.succ 0 p q
  rw [if_neg (Fin.succ_ne_zero i), pairSymbol_zero, pairSymbol_zero] at h
  rw [slicePairSymbol_slicePair, slicePairSymbol_slicePair, slicePair.inner_map_map,
    slicePair.inner_map_map, eq_neg_of_add_eq_zero_left h]

theorem isDiracSymbol_slicePairSymbol : PropertyP.IsDiracSymbol slicePairSymbol where
  inner_add_inner i j p q := by
    obtain ⟨p, rfl⟩ := slicePair.surjective p
    obtain ⟨q, rfl⟩ := slicePair.surjective q
    simp only [slicePairSymbol_slicePair, slicePair.inner_map_map,
      isDiracSymbol_pairSymbol.inner_add_inner, Fin.succ_inj]
  surjective i q := by
    obtain ⟨q, rfl⟩ := slicePair.surjective q
    obtain ⟨p, rfl⟩ := isDiracSymbol_pairSymbol.surjective i.succ q
    exact ⟨slicePair p, slicePairSymbol_slicePair i p⟩

private theorem exists_norm_apply_apply_le {V W X : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X] (B : V →ₗ[ℝ] W →ₗ[ℝ] X) :
    ∃ C, 0 ≤ C ∧ ∀ p q, ‖B p q‖ ≤ C * ‖p‖ * ‖q‖ :=
  ⟨‖B.toContinuousBilinearMap‖, B.toContinuousBilinearMap.opNorm_nonneg,
    B.toContinuousBilinearMap.le_opNorm₂⟩

namespace SliceDatum

variable (D : SliceDatum)

theorem isParallelSymbol_slicePairSymbol : IsParallelSymbol D.pairs D.pairs slicePairSymbol :=
  D.spinc.isParallelSymbol_pairSymbol.of_cylinder D.isParallel_slicePair
    D.isParallel_slicePair_targets fun i p => (slicePairSymbol_slicePair i p).symm

theorem compactResolvent_pairs :
    CompactResolvent D.pairs.jetValue (D.pairs.diracOperator slicePairSymbol 0) :=
  D.isParallelSymbol_slicePairSymbol.compactResolvent isDiracSymbol_slicePairSymbol
    inner_slicePairSymbol fun _ _ => by simp

variable {D} {x y : MonopoleFloer.Field D.Slice}
  {K K' : Lp SlicePair 2 D.metric.volume →L[ℝ] Lp SlicePair 2 D.metric.volume}

/-- **The part of order zero of the extended Hessian** on the sections of the bundle. -/
theorem exists_isExtension_hessian (hx : IsSmoothField x) :
    ∃ K, IsExtension slicePairSymbol K (D.hessian hx) := by
  obtain ⟨C, hC⟩ := exists_jetNorm_perturbationOperator_le D.isTame.smooth hx D.isTame 0
  obtain ⟨B, hB⟩ := (isCompact_range (D.isSmooth_toSection
    (w := (0, x)) ⟨contMDiff_const, hx⟩).continuous_norm).bddAbove
  obtain ⟨A, hA, hAB⟩ := exists_norm_apply_apply_le pairProduct
  refine D.isParallelSymbol_slicePairSymbol.exists_isExtension (C := A * B + C) fun v => ?_
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective v
  set P := D.sectionEquiv (perturbationOperator D.isTame.smooth hx v)
  set L := D.isParallelSymbol_slicePairSymbol.operator
  have h1 : ‖P‖ ≤ C * ‖D.sectionEquiv v‖ := by
    rw [D.sectionEquiv.norm_map, D.sectionEquiv.norm_map, FrameFields.norm_eq, FrameFields.norm_eq]
    exact hC v
  have h2 : ‖D.hessian hx (D.sectionEquiv v) - L (D.sectionEquiv v) - P‖ ≤
      A * B * ‖D.sectionEquiv v‖ := SmoothSection.norm_le_mul fun y => by
    have h3 : P y = D.toSection (0, fieldDerivative D.perturbation ![(extendedSection.symm v).2] x)
        y := congrArg (D.toSection · y) (extendedSection.symm_apply_apply _)
    have h4 : (D.hessian hx (D.sectionEquiv v) - L (D.sectionEquiv v) - P) y =
        slicePair (pairProduct (slicePair.symm (D.toSection (0, x) y))
          (slicePair.symm (D.sectionEquiv v y))) := by
      rw [SmoothSection.coe_sub, Pi.sub_apply, SmoothSection.coe_sub, Pi.sub_apply, h3,
        D.isParallelSymbol_slicePairSymbol.operator_apply]
      exact sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.2
        (hessian_eq hx (isSmoothExtended_symm v.contMDiff) y))
    rw [h4, slicePair.norm_map]
    refine (hAB _ _).trans ?_
    rw [slicePair.symm.norm_map, slicePair.symm.norm_map]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB ⟨y, rfl⟩) hA) (norm_nonneg _)
  rw [add_mul]
  exact (norm_le_norm_sub_add _ P).trans (add_le_add h2 h1)

/-- Square-integrable triples as square-integrable sections. -/
private def lpSections (D : SliceDatum) :
    Lp SpinorPair 2 (frameVolume D.frame) ≃ₗᵢ[ℝ] Lp SlicePair 2 D.metric.volume :=
  D.sectionEquiv.toLinearEquiv.extendOfIsometry
    (toLpIsometry SpinorPair D.isLocalFrameOn).toLinearMap (SmoothSection.toLp D.pairs).toLinearMap
    denseRange_toLpIsometry SmoothSection.denseRange_toLp fun v =>
      ((SmoothSection.toLp D.pairs).norm_map _).trans ((D.sectionEquiv.norm_map v).trans
        ((toLpIsometry SpinorPair D.isLocalFrameOn).norm_map v).symm)

private theorem lpSections_toLp (v : FrameFields D.isLocalFrameOn SpinorPair) :
    lpSections D v.toLp = SmoothSection.toLp D.pairs (D.sectionEquiv v) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ v

variable {Z Z' : Lp SpinorPair 2 (frameVolume D.frame) →L[ℝ] Lp SpinorPair 2 (frameVolume D.frame)}
  {A A' : Module.End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}

private theorem lpSections_perturbed (hZ : IsZeroPart sliceSymbol Z A)
    (hK : IsExtension slicePairSymbol K (D.sectionEquiv.toLinearEquiv.conj A))
    (v : FrameFields D.isLocalFrameOn SpinorPair) : lpSections D
      (perturbed (SeibergWitten.jetValue D.isLocalFrameOn SpinorPair)
        (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one) Z
          (smoothJet D.isLocalFrameOn ⟨v, v.contMDiff⟩)) =
      perturbed D.pairs.jetValue (D.pairs.diracOperator slicePairSymbol 0) K
        (D.sectionEquiv v).jet := by
  have h1 : D.sectionEquiv.toLinearEquiv.conj A (D.sectionEquiv v) = D.sectionEquiv (A v) :=
    congrArg (fun v => D.sectionEquiv (A v)) (D.sectionEquiv.symm_apply_apply v)
  rw [hK.perturbed_jet, h1, hZ v, lpSections_toLp]

/-- **The spectral flow** between symmetric operators on triples is that between the operators on
sections. -/
theorem boundedFlow_eq_of_isZeroPart (hA : A.IsSymmetric) (hA' : A'.IsSymmetric)
    (hZ : IsZeroPart sliceSymbol Z A) (hZ' : IsZeroPart sliceSymbol Z' A')
    (hK : IsExtension slicePairSymbol K (D.sectionEquiv.toLinearEquiv.conj A))
    (hK' : IsExtension slicePairSymbol K' (D.sectionEquiv.toLinearEquiv.conj A')) :
    boundedFlow D.pairs.jetValue (D.pairs.diracOperator slicePairSymbol 0) K K' =
      boundedFlow (SeibergWitten.jetValue D.isLocalFrameOn SpinorPair)
        (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one) Z Z' := by
  have hT := compactResolvent_diracL isCliffordSystem_sliceSymbol D.isLocalFrameOn isFrameChange_one
  have hT' := D.compactResolvent_pairs
  have hc : HasCore (SeibergWitten.jetValue D.isLocalFrameOn SpinorPair)
      (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one)
      fun v : FrameFields D.isLocalFrameOn SpinorPair => smoothJet _ ⟨v, v.contMDiff⟩ :=
    fun f g h => hasCore_smoothJet isCliffordSystem_sliceSymbol _ _ f g fun v => h (.mk _ v.1 v.2)
  have hs {A : Module.End ℝ (FrameFields D.isLocalFrameOn SpinorPair)} (h : A.IsSymmetric) :
      (D.sectionEquiv.toLinearEquiv.conj A).IsSymmetric := fun v w => by
    obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective v
    obtain ⟨w, rfl⟩ := D.sectionEquiv.surjective w
    have h1 (v) : D.sectionEquiv.toLinearEquiv.conj A (D.sectionEquiv v) = D.sectionEquiv (A v) :=
      congrArg (fun v => D.sectionEquiv (A v)) (D.sectionEquiv.symm_apply_apply v)
    rw [h1, h1, D.sectionEquiv.inner_map_map, D.sectionEquiv.inner_map_map, h]
  exact (boundedFlow_eq_of_hasCore hT hT' hc
    (hasCore_comp (hasCore_jet hT') D.sectionEquiv.surjective) (lpSections D)
      (fun v => (congrArg (lpSections D) (jetValue_smoothJet v)).trans
        ((lpSections_toLp v).trans (SmoothSection.jetValue_jet _).symm))
      (hZ'.mem_symmOps isCliffordSystem_sliceSymbol hA') (hK.mem_symmOps hT' (hs hA))
        (hK'.mem_symmOps hT' (hs hA')) (lpSections_perturbed hZ hK)
          (lpSections_perturbed hZ' hK')).symm

/-- **The spectral flow between extended Hessians** is the flow between the pairs. -/
theorem boundedFlow_eq_flow (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hK : IsExtension slicePairSymbol K (D.hessian hx))
    (hK' : IsExtension slicePairSymbol K' (D.hessian hy)) :
    boundedFlow D.pairs.jetValue (D.pairs.diracOperator slicePairSymbol 0) K K' = D.flow x y :=
  boundedFlow_eq_of_isZeroPart (isSymmetric_sliceOperator _ _ hx D.isGradientOf_functional)
    (isSymmetric_sliceOperator _ _ hy D.isGradientOf_functional) (isZeroPart_zeroPart hx)
      (isZeroPart_zeroPart hy) hK hK'

end SliceDatum

end FurtherProofs.MonopoleKnot
