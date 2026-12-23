/-
The spectral flow of the perturbed Hessians to a gauge transform over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Extension
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.GaugeFlow

/-!
# Perturbed Hessians and gauge transformations over an orbifold

Over a closed three-dimensional orbifold, which is the quotient of a manifold by involutions, the
spectral flow of the perturbed Hessians from a connection to a gauge transform of it is four times
the difference of the values of the Chern-Simons function.  The perturbation does not matter:
conjugation carries the flow from the perturbed Hessian to the unperturbed one at the connection to
the one at the transform.

## Main results

* `FurtherProofs.Orbifold.IsSliceFlow.map`: an isometry of the smooth sections carries spectral
  flows along.
* `FurtherProofs.Orbifold.IsSliceFlow.eq_of_map`: the flow to the image under an isometry.
* `FurtherProofs.Orbifold.SliceTerm.eq_four_mul`: the flow to a gauge transform.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FarTopology.InstantonClosed
open FurtherProofs.InstantonKnot (boundedFlow_eq_of_hasCore hasCore_comp inner_pairSymbol
  isDiracSymbol_pairSymbol pairSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]

section Isometry

variable {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
  {D D' C C' : End ℝ (SmoothSection F)} {m : ℤ}

/-- **An isometry of the smooth sections** carries spectral flows along. -/
theorem IsSliceFlow.map (h : IsSliceFlow β D D' m)
    (hβ : IsParallelSymbol F F β) (hβ' : PropertyP.IsDiracSymbol β)
    (hβs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫) (hD' : D'.IsSymmetric) (hC : C.IsSymmetric)
    (hC' : C'.IsSymmetric) {K K' : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume} (hK : IsExtension β K C)
    (hK' : IsExtension β K' C') (U : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F)
    (hU : ∀ u, U (D u) = C (U u)) (hU' : ∀ u, U (D' u) = C' (U u)) : IsSliceFlow β C C' m := by
  obtain ⟨Z, Z', hZ, hZ', rfl⟩ := h
  have hF := hβ.compactResolvent hβ' hβs (B := 0) fun f g => by simp
  let t := (SmoothSection.toLp F).toLinearMap
  let L : Lp V 2 T.volume ≃ₗᵢ[ℝ] Lp V 2 T.volume := U.toLinearEquiv.extendOfIsometry t t
    SmoothSection.denseRange_toLp SmoothSection.denseRange_toLp fun u =>
      ((SmoothSection.toLp F).norm_map _).trans
        ((U.norm_map u).trans ((SmoothSection.toLp F).norm_map u).symm)
  have hL (u : SmoothSection F) : L (SmoothSection.toLp F u) = SmoothSection.toLp F (U u) :=
    LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ u
  exact ⟨K, K', hK, hK', (boundedFlow_eq_of_hasCore hF hF (hasCore_jet hF)
    (hasCore_comp (hasCore_jet hF) U.surjective) L
    (fun u => by rw [SmoothSection.jetValue_jet, hL, SmoothSection.jetValue_jet])
    (hZ'.mem_symmOps hF hD') (hK.mem_symmOps hF hC) (hK'.mem_symmOps hF hC')
    (fun u => by rw [hZ.perturbed_jet, hL, hU, hK.perturbed_jet])
    fun u => by rw [hZ'.perturbed_jet, hL, hU', hK'.perturbed_jet]).symm⟩

/-- **The flow to the image under an isometry** does not depend on the operator. -/
theorem IsSliceFlow.eq_of_map {l : ℤ} (hβ : IsParallelSymbol F F β)
    (hβ' : PropertyP.IsDiracSymbol β) (hβs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hD : D.IsSymmetric) (hD' : D'.IsSymmetric) (hC : C.IsSymmetric) (hC' : C'.IsSymmetric)
    (h : IsSliceFlow β D C m) (h' : IsSliceFlow β D' C' l)
    (U : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F) (hU : ∀ u, U (D u) = C (U u))
    (hU' : ∀ u, U (D' u) = C' (U u)) : m = l := by
  obtain ⟨K, L, hK, hL, -⟩ := id h
  obtain ⟨K', L', hK', hL', -⟩ := id h'
  have h1 : IsSliceFlow β D D' _ := ⟨K, K', hK, hK', rfl⟩
  have h2 := (h1.add hβ hβ' hβs hD hD' hC' h').unique
    (h.add hβ hβ' hβs hD hC hC' (h1.map hβ hβ' hβs hD' hC hC' hL hL' U hU hU'))
  linarith

end Isometry

variable {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : X → ℍ[ℝ]} {k : ℤ}

/-- The part of order zero of the extended Hessian without a perturbation. -/
theorem QuaternionBundle.exists_isExtension_hessian (hA : F.IsConnection A) :
    ∃ K, IsExtension pairSymbol K (F.hessian hA.1) := by
  obtain ⟨K, hK⟩ := (0 : SliceTerm F).exists_isExtension_hessian hA
  have h1 : (0 : SliceTerm F).hessian hA = F.hessian hA.1 :=
    add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
  exact ⟨K, h1 ▸ hK⟩

/-- **The spectral flow of the perturbed Hessians to a gauge transform** is four times the
difference of the values of the Chern-Simons function. -/
theorem SliceTerm.eq_four_mul [IsInvolutive I X] (S : SliceTerm F) (hA : F.IsConnection A)
    (hu : u ∈ F.gaugeGroup) (h : IsSliceFlow (F := F.imaginaryPairs) pairSymbol (S.hessian hA)
      (S.hessian (hA.gaugeTransform hu)) k) :
    (k : ℝ) = 4 * F.chernSimonsDifference A (F.gaugeTransform u A) := by
  have hB := hA.gaugeTransform hu
  obtain ⟨K, hK⟩ := QuaternionBundle.exists_isExtension_hessian hA
  obtain ⟨L, hL⟩ := QuaternionBundle.exists_isExtension_hessian hB
  have h1 : IsSliceFlow pairSymbol (F.hessian hA.1) (F.hessian hB.1) _ := ⟨K, L, hK, hL, rfl⟩
  refine (congrArg Int.cast (h.eq_of_map F.isParallelSymbol_imaginaryPairs
    isDiracSymbol_pairSymbol inner_pairSymbol (S.isSymmetric_hessian hA)
    (QuaternionBundle.isSymmetric_hessian hA.1) (S.isSymmetric_hessian hB)
    (QuaternionBundle.isSymmetric_hessian hB.1) h1 (QuaternionBundle.conjPairs hu)
    (fun p => (S.hessian_gaugeTransform hA hu p).symm)
    fun p => (QuaternionBundle.hessian_gaugeTransform hA hu p).symm)).trans
      (h1.eq_four_mul hA hu)

end FurtherProofs.Orbifold
