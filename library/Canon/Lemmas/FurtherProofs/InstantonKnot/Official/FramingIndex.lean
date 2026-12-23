/-
Indices of the framings of the operators of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Extension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceShift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.EndOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.TwoUnits

/-!
# Indices of the framings of the operators of connections

The operator that orients a connection has a framing by finite-dimensional spaces.  Its index is the
spectral flow from the complex linear part of the perturbed Hessian to the perturbed Hessian, both
less a small number.

## Main results

* `FurtherProofs.InstantonKnot.IsPathSpace.eventually_isSliceFlow`: the case of operators of a
  slice.
* `FurtherProofs.InstantonKnot.Official.eventually_isSliceFlow_of_isFraming`: the theorem.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open FarTopology.InstantonClosed (perturbed perturbed_apply)
open FarTopology.InstantonClosed.Cylinder (complexPart complexPart_apply isSymmetric_complexPart)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {K : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume}
  {D D' : Module.End ℝ (SmoothSection F)}

/-- **The index of a framing of the operator of an end** is a spectral flow of operators of a
slice. -/
theorem IsPathSpace.eventually_isSliceFlow (hβ : IsParallelSymbol F F β)
    (hβ' : PropertyP.IsDiracSymbol β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    {P Q J : Module.End ℝ (SmoothSection F)} {hP : SpectralFlow.SolvableOperator P}
    {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}
    {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F} {R : X → X}
    (h : IsPathSpace hP Φ (fun _ j : Ioi (0 : ℝ) => (j : ℝ)) fun i _ => (i : Ioi (0 : ℝ)).1)
    (hc : HasSmoothCore hP) (hQ : IsBoundedTerm hP Q)
    (hQs : Q.IsSymmetric) (hJ : IsBoundedTerm hP J) (hJJ : ∀ u, J (J u) = -u)
    (hskew : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hR : IsBoundedTerm hP (P - complexPart J P))
    (hD : IsPathOperator P (fun t => switchedTerm P Q J (Real.smoothTransition (-t))) Φ R)
    {Q₀ : Set (X → ℝ)} {b : SingularInstanton.Border X X} (hb : b.IsFraming R U₀ U₀ Q₀)
    (hD' : Q - P = D) {K K' : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume}
    (hK : IsExtension β K (complexPart J D)) (hK' : IsExtension β K' D) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), IsSliceFlow β (complexPart J D - γ • LinearMap.id)
      (D - γ • LinearMap.id) ((b.n : ℤ) - b.m) := by
  subst hD'
  have hF := hβ.compactResolvent_zero hβ' hs
  have hDs : (Q - P).IsSymmetric := hQs.sub hP.isSymmetric
  refine (h.eventually_sub_eq_boundedFlow hc hQ hQs hJ hJJ hskew hR hD hb hF
    SmoothSection.denseRange_toLp SmoothSection.jetValue_jet
    (hK.mem_symmOps hF (isSymmetric_complexPart hskew hDs)) (hK'.mem_symmOps hF hDs)
    hK.perturbed_jet hK'.perturbed_jet).mono
    fun γ hγ => ⟨_, _, hK.sub_smul γ, hK'.sub_smul γ, hγ.symm⟩

end Extension

namespace Official

open SingularInstanton (Border)
open InstantonFloer.Admissible (UnitField endOperator weightedSections FramePairPath)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)
  {B α : FrameOneForm A} (hB : P.IsConnection B) {w : Set M}

/-- The complex structure has order zero. -/
theorem isBoundedTerm_fieldEnd {ι : Type*} [Fintype ι]
    {v : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin 3))}
    {T : Module.End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)} {a b}
    (h : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings.IsDirac v T a b) :
    IsBoundedTerm h.solvableOperator (fieldEnd ho hA ξ hB) :=
  (isFunctionLinear_of_field (fieldEnd_apply ho hA ξ hB)).isBoundedTerm h

/-- The Hessian commutes with the complex structure up to a term of order zero. -/
theorem isBoundedTerm_sub_complexPart {ι : Type*} [Fintype ι]
    {v : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin 3))}
    {T : Module.End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)} {a b}
    (h : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings.IsDirac v T a b)
    (hc : (quaternionBundle (I := I) g ho hA hB).IsConnection (toForm g ho hA (α - B))) :
    IsBoundedTerm h.solvableOperator ((quaternionBundle (I := I) g ho hA hB).hessian hc.1 -
      complexPart (fieldEnd ho hA ξ hB) ((quaternionBundle (I := I) g ho hA hB).hessian hc.1)) := by
  have h1 := ((QuaternionBundle.hasSymbol_hessian hc.1).isFunctionLinear_commutator
    (fieldEnd_apply ho hA ξ hB) fun i x p =>
      Subtype.ext (hessianMap_fieldMap _ i p.1).symm).isBoundedTerm h
  refine (congrArg (IsBoundedTerm h.solvableOperator) (LinearMap.ext fun u => ?_)).mp
    (((isBoundedTerm_fieldEnd ho hA ξ hB h).comp h1).smul (1 / 2))
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply, complexPart_apply,
    map_sub]
  rw [fieldEnd_fieldEnd]
  module

variable [MeasurableSpace M] [BorelSpace M] (π : InstantonWeb.Perturbation A univ w)
  {L : SpinLift P (univ \ (∅ ∪ w))} {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)}

/-- The complex linear part of the perturbed Hessian has a part of order zero. -/
theorem exists_isExtension_complexPart
    (hc : (quaternionBundle (I := I) g ho hA hB).IsConnection (toForm g ho hA (α - B))) :
    ∃ K, IsExtension pairSymbol K (complexPart (fieldEnd ho hA ξ hB) (S.hessian hc)) := by
  obtain ⟨K, hK⟩ := S.exists_isExtension_hessian hc
  obtain ⟨a, b, h₀⟩ := QuaternionBundle.exists_isDirac_hessian hc.1
  have hQ : IsBoundedTerm h₀.solvableOperator (S.hessianTerm hc) :=
    SliceTerm.isBoundedTerm_hessianTerm hc hc
  have hJ := isBoundedTerm_fieldEnd ho hA ξ hB h₀
  obtain ⟨C, hC⟩ := ((hQ.sub ((hQ.sub (hJ.comp (hQ.comp hJ))).smul (1 / 2))).add
    (isBoundedTerm_sub_complexPart ho hA ξ hB h₀ hc)).neg.isScaleBounded_zero
  refine IsExtension.exists_of_norm_sub_le
    (quaternionBundle (I := I) g ho hA hB).isParallelSymbol_imaginaryPairs hK (C := C) fun v => ?_
  have h1 := hC v
  simp only [pow_zero, LinearEquiv.coe_one, id_eq] at h1
  refine (congrArg norm ?_).trans_le h1
  have h2 (u) : S.hessian hc u =
      (quaternionBundle (I := I) g ho hA hB).hessian hc.1 u + S.hessianTerm hc u := rfl
  simp only [complexPart_apply, h2, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, map_add]
  module

/-- **The index of a framing** of the operator of a connection is the spectral flow from the complex
linear part of the perturbed Hessian to the perturbed Hessian, both less a small number. -/
theorem eventually_isSliceFlow_of_isFraming (hS : IsTermOf g ho hA π L hB S)
    (hα : P.IsConnection α)
    (hc : (quaternionBundle (I := I) g ho hA hB).IsConnection (toForm g ho hA (α - B)))
    {b : Border (FramePairPath A) (FramePairPath A)} {Q : Set (FramePairPath A → ℝ)}
    (hb : b.IsFraming (endOperator ξ π L α) (weightedSections P) (weightedSections P) Q) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), IsSliceFlow pairSymbol
      (complexPart (fieldEnd ho hA ξ hB) (S.hessian hc) - γ • LinearMap.id)
      (S.hessian hc - γ • LinearMap.id) ((b.n : ℤ) - b.m) := by
  obtain ⟨a, b', h₀⟩ := QuaternionBundle.exists_isDirac_hessian hc.1
  have h := isDirac_neg h₀
  have hv (v x) :
    ((S.hessianTerm hc - -(quaternionBundle (I := I) g ho hA hB).hessian hc.1) v x).1 =
      ((quaternionBundle (I := I) g ho hA hB).hessian hc.1 v x).1 +
        WithLp.toLp 2 (0, S.deriv (toForm (I := I) g ho hA (α - B)) (fun y => (v y).1.snd) x) := by
    rw [sub_neg_eq_add, add_comm]
    rfl
  have hR : IsBoundedTerm h.solvableOperator (-(quaternionBundle (I := I) g ho hA hB).hessian hc.1 -
      complexPart (fieldEnd ho hA ξ hB)
        (-(quaternionBundle (I := I) g ho hA hB).hessian hc.1)) := by
    refine (congrArg (IsBoundedTerm h.solvableOperator) (LinearMap.ext fun u => ?_)).mp
      ((isBoundedTerm_sub_complexPart ho hA ξ hB h hc).neg)
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, complexPart_apply, map_neg]
    module
  obtain ⟨K, hK⟩ := exists_isExtension_complexPart ho hA ξ hB (S := S) hc
  obtain ⟨K', hK'⟩ := S.exists_isExtension_hessian hc
  exact (isPathSpace_weightedSections g ho hA hB h).eventually_isSliceFlow
    (quaternionBundle (I := I) g ho hA hB).isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol
    inner_pairSymbol (hasSmoothCore_of_isDirac h)
    ((SliceTerm.isBoundedTerm_hessianTerm hc hc).of_isDirac h₀ h)
    (SliceTerm.isSymmetric_hessianTerm hc) (isBoundedTerm_fieldEnd ho hA ξ hB h)
    (fieldEnd_fieldEnd ho hA ξ hB) (inner_fieldEnd ho hA ξ hB) hR
    (isPathOperator_endOperator ho hA ξ hB π hS hα hv h) hb
    ((sub_neg_eq_add _ _).trans (add_comm _ _)) hK hK'

end Official

end FurtherProofs.InstantonKnot
