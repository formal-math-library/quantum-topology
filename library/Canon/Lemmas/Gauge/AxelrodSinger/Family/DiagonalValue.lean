/-
Twisted forms on pairs with a value on the diagonal.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Family.Contraction
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Values on the diagonal

A form on `M` with values in `ad P ⊗ ad P` is an equivariant family over the points of the bundle,
read in one parallel section.  A twisted form on pairs of distinct points has such a form as
value on the diagonal when each of its components in one section extends to the face of the polar
coordinates with the value of that component at the first point.  A polar kernel has as value its
diagonal part less the inner product times the angular form.

## Main definitions and results

* `Gauge.AxelrodSinger.diagComponent`: a component along one section.
* `Gauge.AxelrodSinger.IsDiagonalForm`, `Gauge.AxelrodSinger.IsDiagonalDeriv`: forms on `M` and
  their derivatives.
* `Gauge.AxelrodSinger.HasDiagonalValue`: the value on the diagonal.
* `Gauge.AxelrodSinger.IsPolarKernel.hasFaceValue`: the value of a polar kernel.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP) {k : ℕ}

/-- The component along `ξ ⊗ ζ` of a form with values in bilinear forms, read along a section. -/
def diagComponent (σ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (s : M → P.E) (ξ ζ : E) : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ :=
  fun y => (componentAt ξ ζ).compContinuousAlternatingMap (σ (s y))

/-- The family `σ` is a smooth form on `M` with values in `ad P ⊗ ad P`. -/
structure IsDiagonalForm
    (σ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) : Prop where
  /-- Equivariance. -/
  equivariant : ∀ (a : G) (p : P.E) (v : Fin k → E₃) (ξ ζ : E),
    σ (op a • p) v ξ ζ = σ p v (adjointMap I a ξ) (adjointMap I a ζ)
  /-- Smoothness along parallel sections. -/
  smooth : ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ ξ ζ : E,
    Manifold.IsSmoothFormOn (𝓡 3) U (diagComponent σ s ξ ζ)

/-- The form `σ` is the derivative of `β`. -/
def IsDiagonalDeriv (β : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (σ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) : Prop :=
  ∀ (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ ξ ζ : E, ∀ y ∈ U,
    Manifold.extDeriv (𝓡 3) (diagComponent β s ξ ζ) y = diagComponent σ s ξ ζ y

/-- The form `L` on pairs has the value `σ` on the diagonal: in polar coordinates its components
along one parallel section extend to depth zero with the value of those of `σ` at the first
point. -/
def HasDiagonalValue
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin k]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (σ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) : Prop :=
  ∀ (x₀ : M) (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ ξ ζ : E,
    HasFaceValue ((𝓡 3).prod (𝓡 3)) (chartPair x₀) (chartPairDomain x₀ U) polarDepth polarFace
      (pairComponent L s s ξ ζ) (pointValue x₀ (diagComponent σ s ξ ζ))

variable {Θ}

/-- The pull-back of a form of the first point on a vector. -/
theorem pointValue_apply (x₀ : M) (θ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ)
    {q : PolarSpace} (hq : q.1 ∈ (extChartAt (𝓡 3) x₀).target) (v : Fin k → PolarSpace) :
    pointValue x₀ θ q v = θ ((extChartAt (𝓡 3) x₀).symm q.1) fun i =>
      tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm q.1)
        ((extChartAt (𝓡 3) x₀).symm q.1) (v i).1 := by
  set φ := extChartAt (𝓡 3) x₀
  have hψ : MDifferentiableAt 𝓘(ℝ, E₃) (𝓡 3) φ.symm q.1 :=
    ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hq)).mdifferentiableAt (by simp)
  have h1 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3)
    (show φ.symm q.1 ∈ (chartAt E₃ x₀).source by
      rw [← extChartAt_source (𝓡 3)]; exact φ.map_target hq)
  rw [show φ (φ.symm q.1) = q.1 from φ.right_inv hq,
    ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h1
  have h2 := hψ.hasMFDerivAt
  rw [h1] at h2
  have h3 := (h2.comp q (f := fun q : PolarSpace => q.1) hasFDerivAt_fst.hasMFDerivAt).mfderiv
  refine congrArg (θ (φ.symm q.1)) (funext fun i => ?_)
  exact congrArg (fun L : PolarSpace →L[ℝ] E₃ => L (v i)) h3

omit [IsManifold (𝓡 3) ∞ M] in
theorem pointValue_sub (x₀ : M) (θ θ' : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ) :
    pointValue x₀ (θ - θ') = pointValue x₀ θ - pointValue x₀ θ' :=
  Manifold.pullback_sub _ θ θ'

variable {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **The value of a polar kernel** is its diagonal part less the inner product times the angular
form. -/
theorem IsPolarKernel.hasFaceValue (h : IsPolarKernel Θ B τ hτ L ρ) (x₀ : M) {U : Set M}
    {s : M → P.E} (hs : IsParallelSection Θ U s) (ξ ζ : E) :
    HasFaceValue ((𝓡 3).prod (𝓡 3)) (chartPair x₀) (chartPairDomain x₀ U) polarDepth polarFace
      (pairComponent L s s ξ ζ) fun q => pointValue x₀ (diagComponent ρ s ξ ζ) q -
        B ξ ζ • angularForm (fun q => Manifold.framedDirection x₀ τ (q.1, q.2.2))
          (polarConnection hτ x₀) q := by
  obtain ⟨F, hF, hFp, hFf⟩ := h.boundary x₀ U s hs ξ ζ
  refine ⟨F, hF, hFp, fun q hq h0 => ?_⟩
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : (fun i => polarFace (v i)) = ![polarFace (v 0), polarFace (v 1)] :=
    funext fun i => by fin_cases i <;> rfl
  show F q (fun i => polarFace (v i)) = _ - B ξ ζ * angularForm _ _ q fun i => polarFace (v i)
  rw [hv, hFf q hq h0 _ _ rfl rfl]
  refine congrArg (· - _) ?_
  show _ = pointValue x₀ (diagComponent ρ s ξ ζ) q fun i => polarFace (v i)
  rw [pointValue_apply x₀ _ hq.1 fun i => polarFace (v i)]
  show ρ (s _) _ ξ ζ = ρ (s ((extChartAt (𝓡 3) x₀).symm q.1)) _ ξ ζ
  exact congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A ξ ζ)
    (congrArg (ρ (s _)) (funext fun i => by fin_cases i <;> rfl))

end Gauge.AxelrodSinger

end
