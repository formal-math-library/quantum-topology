/-
Spectral flows from reducible connections and the framings of operators.
-/
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.CanonicalFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.TwoUnits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FramingIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PathIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.EndOperators

/-!
# Spectral flows from reducible connections

The spectral flow from the extended Hessian at one connection to the perturbed Hessian at another
is, modulo two, the sum of the indices of framings of the operators of the two connections.  The
indices of the framings of all reducible connections are equal modulo two.

## Main results

* `FurtherProofs.InstantonKnot.Official.eventually_even_of_isSliceFlow`: flows and framings.
* `FurtherProofs.InstantonKnot.Official.eventually_even_of_isSpectralFlow`: the same for the
  Hessians on pairs.
* `FurtherProofs.InstantonKnot.Official.exists_isSpectralFlow`: the flow exists.
* `FurtherProofs.InstantonKnot.Official.even_of_isReducible`: framings of reducible connections.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open FarTopology.InstantonClosed.Cylinder (complexPart complexPart_comm isSymmetric_complexPart)
open InstantonFloer.Admissible
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

section Slices

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P P' : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)
  {B θ θ' α : FrameOneForm A} (hB : P.IsConnection B) {w w' : Set M} [MeasurableSpace M]
  [BorelSpace M] (π : InstantonWeb.Perturbation A univ w) {L : SpinLift P (univ \ (∅ ∪ w))}
  {L' : SpinLift P' (univ \ (∅ ∪ w'))} {b b₀ b' : Border (FramePairPath A) (FramePairPath A)}
  {Q Q' : Set (FramePairPath A → ℝ)} {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)}

omit [MeasurableSpace M] [BorelSpace M] in
private theorem isSymmetric_sub_smul
    {D : Module.End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)}
    (hD : D.IsSymmetric) (γ : ℝ) : (D - γ • LinearMap.id).IsSymmetric := fun u v => by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
    inner_sub_right, hD u v, real_inner_smul_left, real_inner_smul_right]

/-- The index of a framing of the operator of a connection without perturbation. -/
private theorem eventually_isSliceFlow_nil (hθ : P.IsConnection θ)
    (hb : b.IsFraming (endOperator ξ ([] : InstantonWeb.Perturbation A univ w) L θ)
      (weightedSections P) (weightedSections P) Q) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), IsSliceFlow pairSymbol
      (complexPart (fieldEnd ho hA ξ hB) ((quaternionBundle (I := I) g ho hA hB).hessian
        (isConnection_toForm g ho hA hB (isOneForm_sub hθ hB)).1) - γ • LinearMap.id)
      ((quaternionBundle (I := I) g ho hA hB).hessian
        (isConnection_toForm g ho hA hB (isOneForm_sub hθ hB)).1 - γ • LinearMap.id)
      ((b.n : ℤ) - b.m) := by
  have hc := isConnection_toForm (I := I) g ho hA hB (isOneForm_sub hθ hB)
  have hz : toForm (I := I) g ho hA (0 : FrameOneForm A) = 0 := by
    simpa using toForm_add (I := I) g ho hA (0 : FrameOneForm A) 0
  have hS : IsTermOf g ho hA ([] : InstantonWeb.Perturbation A univ w) L hB 0 := fun B' _ => by
    rw [FlatModel.gradient_nil_eq, hz]
    rfl
  have h0 : (0 : SliceTerm (quaternionBundle (I := I) g ho hA hB)).hessian hc =
      (quaternionBundle (I := I) g ho hA hB).hessian hc.1 :=
    add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
  simpa only [h0] using eventually_isSliceFlow_of_isFraming ho hA ξ hB _ hS hθ hc hb

/-- **The flow from one connection to another** is, modulo two, the sum of the indices of framings
of the operators of the two connections. -/
theorem eventually_even_of_isSliceFlow (hS : IsTermOf g ho hA π L hB S) (hθ : P.IsConnection θ)
    (hα : P.IsConnection α) (hn : IsNondegenerate g π L α)
    (hb : b.IsFraming (endOperator ξ π L α) (weightedSections P) (weightedSections P) Q)
    (hb₀ : b₀.IsFraming (endOperator ξ ([] : InstantonWeb.Perturbation A univ w) L θ)
      (weightedSections P) (weightedSections P) Q') :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ m : ℤ, IsSliceFlow pairSymbol
      ((quaternionBundle (I := I) g ho hA hB).hessian
        (isConnection_toForm g ho hA hB (isOneForm_sub hθ hB)).1 - γ • LinearMap.id)
      (S.hessian (isConnection_toForm g ho hA hB (isOneForm_sub hα hB))) m →
        Even (m + (b₀.n - b₀.m) - (b.n - b.m)) := by
  have hF := (quaternionBundle (I := I) g ho hA hB).isParallelSymbol_imaginaryPairs
  have hc := isConnection_toForm (I := I) g ho hA hB (isOneForm_sub hα hB)
  have hs {D} := isSymmetric_sub_smul (I := I) (g := g) ho hA hB (D := D)
  have hJ {D : Module.End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)}
      (hD : D.IsSymmetric) := isSymmetric_complexPart (inner_fieldEnd ho hA ξ hB) hD
  have hJ' (D : Module.End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs))
      (γ : ℝ) (u) : (complexPart (fieldEnd ho hA ξ hB) D - γ • LinearMap.id : Module.End ℝ _)
        (fieldEnd ho hA ξ hB u) = fieldEnd ho hA ξ hB
          ((complexPart (fieldEnd ho hA ξ hB) D - γ • LinearMap.id : Module.End ℝ _) u) := by
    simp [complexPart_comm (fieldEnd_fieldEnd ho hA ξ hB)]
  obtain ⟨K, hK⟩ := S.exists_isExtension_hessian hc
  have hH := S.isSymmetric_hessian hc
  have hθs := QuaternionBundle.isSymmetric_hessian
    (isConnection_toForm (I := I) g ho hA hB (isOneForm_sub hθ hB)).1
  filter_upwards [eventually_isSliceFlow_of_isFraming ho hA ξ hB π hS hα hc hb,
    eventually_isSliceFlow_nil ho hA ξ hB hθ hb₀, eventually_isSliceFlow_zero hF
      isDiracSymbol_pairSymbol inner_pairSymbol hH hK (bijective_hessian hS hα hn).2]
    with γ h1 h2 h3 m hm
  have h4 := h2.add hF isDiracSymbol_pairSymbol inner_pairSymbol (hs (hJ hθs) γ) (hs hθs γ) hH hm
  have h5 := h1.add hF isDiracSymbol_pairSymbol inner_pairSymbol (hs (hJ hH) γ) (hs hH γ) hH h3
  have h6 := (h4.add hF isDiracSymbol_pairSymbol inner_pairSymbol (hs (hJ hθs) γ) hH
    (hs (hJ hH) γ) (h5.symm hF isDiracSymbol_pairSymbol inner_pairSymbol (hs (hJ hH) γ) hH)).even hF
      isDiracSymbol_pairSymbol inner_pairSymbol (hs (hJ hθs) γ) (hs (hJ hH) γ)
        (fieldEnd_fieldEnd ho hA ξ hB) (inner_fieldEnd ho hA ξ hB) (hJ' _ γ) (hJ' _ γ)
  rwa [show m + (b₀.n - b₀.m) - (b.n - b.m) = b₀.n - b₀.m + m + -(b.n - b.m + 0) by ring]

/-- The indices of framings of the operators of two connections with parallel units are equal modulo
two. -/
theorem even_of_isParallelUnit (hθ : P.IsConnection θ) (hθ' : P'.IsConnection θ') {s s' : M → ℍ[ℝ]}
    (hs : (quaternionBundle (I := I) g ho hA hθ).IsParallelUnit
      (toForm (I := I) g ho hA (θ - θ)) s)
    (hs' : (quaternionBundle (I := I) g ho hA hθ').IsParallelUnit
      (toForm (I := I) g ho hA (θ' - θ')) s')
    (hb : b.IsFraming (endOperator ξ ([] : InstantonWeb.Perturbation A univ w) L θ)
      (weightedSections P) (weightedSections P) Q)
    (hb' : b'.IsFraming (endOperator ξ ([] : InstantonWeb.Perturbation A univ w') L' θ')
      (weightedSections P') (weightedSections P') Q') :
    Even ((b.n : ℤ) - b.m + (b'.n - b'.m)) := by
  have key {P : BifoldBundle A} {θ : FrameOneForm A} (hθ : P.IsConnection θ) (γ : ℝ) :=
    isSymmetric_sub_smul (I := I) (g := g) ho hA hθ (isSymmetric_complexPart
      (inner_fieldEnd ho hA ξ hθ) (QuaternionBundle.isSymmetric_hessian
        (isConnection_toForm (I := I) g ho hA hθ (isOneForm_sub hθ hθ)).1)) γ
  obtain ⟨γ, h1, h2⟩ := ((eventually_isSliceFlow_nil ho hA ξ hθ hθ hb).and
    (eventually_isSliceFlow_nil ho hA ξ hθ' hθ' hb')).exists
  exact QuaternionBundle.IsParallelUnit.even_add
    (isConnection_toForm (I := I) g ho hA hθ (isOneForm_sub hθ hθ))
    (isConnection_toForm (I := I) g ho hA hθ' (isOneForm_sub hθ' hθ')) hs hs'
    (sum_fieldValue_sq ho hA ξ)
    (J := fieldEnd ho hA ξ hθ) (J' := fieldEnd ho hA ξ hθ') (fun _ _ => rfl) (fun _ _ => rfl)
    (key hθ γ) (key hθ' γ) (fun u => by simp [complexPart_comm (fieldEnd_fieldEnd ho hA ξ hθ)])
    (fun u => by simp [complexPart_comm (fieldEnd_fieldEnd ho hA ξ hθ')]) γ h1 h2

end Slices

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P P' : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {ξ : UnitField g}
  {θ θ' α : FrameOneForm A} {w w' : Set M} {π : InstantonWeb.Perturbation A univ w}
  {L : SpinLift P (univ \ (∅ ∪ w))} {L' : SpinLift P' (univ \ (∅ ∪ w'))}
  {b b₀ b' : Border (FramePairPath A) (FramePairPath A)}

include ho hA

/-- **The spectral flow** from one connection to another exists. -/
theorem exists_isSpectralFlow (hθ : P.IsConnection θ) (hα : P.IsConnection α) (δ : ℝ) :
    ∃ n : ℤ, SpectralFlow.IsSpectralFlow (hessianPath g π L θ α δ) 0 1 n := by
  borelize M
  obtain ⟨S, hS⟩ := exists_isTermOf (I := I) g ho hA π L hα
  let F := quaternionBundle (I := I) g ho hA hα
  have hc := isConnection_toForm (I := I) g ho hA hα (isOneForm_sub hθ hα)
  obtain ⟨K, hK⟩ := (0 : SliceTerm F).exists_isExtension_hessian hc
  obtain ⟨K', hK'⟩ := S.exists_isExtension_hessian
    (isConnection_toForm (I := I) g ho hA hα (isOneForm_sub hα hα))
  have h : (0 : SliceTerm F).hessian hc = F.hessian hc.1 :=
    add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
  exact ⟨_, (isSpectralFlow_hessianPath_iff ho hA hα hS hθ hα δ _).2
    ⟨_, K', (h ▸ hK).sub_smul δ, hK', rfl⟩⟩

variable [ConnectedSpace M]

/-- **The spectral flow between two connections** is, modulo two, the sum of the indices of framings
of their operators. -/
theorem eventually_even_of_isSpectralFlow (hθ : P.IsConnection θ) (hα : P.IsConnection α)
    (hn : IsNondegenerate g π L α) (hb : IsFraming P (endOperator ξ π L α) b)
    (hb₀ : IsFraming P (endOperator ξ ([] : InstantonWeb.Perturbation A univ w) L θ) b₀) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n : ℤ, SpectralFlow.IsSpectralFlow (hessianPath g π L θ α δ) 0 1 n →
      Even (n + (b₀.n - b₀.m) - (b.n - b.m)) := by
  borelize M
  obtain ⟨S, hS⟩ := exists_isTermOf (I := I) g ho hA π L hα
  filter_upwards [eventually_even_of_isSliceFlow ho hA ξ hα π hS hθ hα hn
    ((isFraming_endOperator_iff ho hA ξ hα).1 hb).2
    ((isFraming_endOperator_iff ho hA ξ hθ).1 hb₀).2] with δ h n hδ
  exact h n ((isSpectralFlow_hessianPath_iff ho hA hα hS hθ hα δ n).1 hδ)

/-- **The framings of reducible connections** have equal indices modulo two. -/
theorem even_of_isReducible (hθ : IsReducible P θ) (hθ' : IsReducible P' θ')
    (hb : IsFraming P (endOperator ξ ([] : InstantonWeb.Perturbation A univ w) L θ) b)
    (hb' : IsFraming P' (endOperator ξ ([] : InstantonWeb.Perturbation A univ w') L' θ') b') :
    Even ((b.n : ℤ) - b.m + (b'.n - b'.m)) := by
  borelize M
  obtain ⟨s, hs⟩ := (isReducible_iff (I := I) (g := g) ho hA hθ.1 hθ.1).1 hθ
  obtain ⟨s', hs'⟩ := (isReducible_iff (I := I) (g := g) ho hA hθ'.1 hθ'.1).1 hθ'
  exact even_of_isParallelUnit ho hA ξ hθ.1 hθ'.1 hs hs'
    ((isFraming_endOperator_iff ho hA ξ hθ.1).1 hb).2
    ((isFraming_endOperator_iff ho hA ξ hθ'.1).1 hb').2

end FurtherProofs.InstantonKnot.Official
