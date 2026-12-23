/-
Propagator kernels over an open set of first points.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Interface

/-!
# Local propagator kernels

The existence of the propagator kernel is local in the first point: over a small open set of
first points it is the cut-off parametrix less a smooth correction. These are the two properties
of such a piece from which the global kernel is glued.

## Main definitions

* `Gauge.AxelrodSinger.IsKernelOn`: the defining properties of the kernel over an open set.
* `Gauge.AxelrodSinger.HasPolarExtensionOn`: smoothness at the diagonal over it, with the value of
  the angular form on the face as soon as one vector is vertical.

This file contains auxiliary definitions only.
-/

open MulOpposite Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP)

/-- The family `L` has the properties of the propagator kernel at the pairs whose first point lies
over `V`. -/
structure IsKernelOn [T2Space M] [CompactSpace M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) M) (B : LinearMap.BilinForm ℝ E) (V : Set M)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) : Prop where
  /-- The kernel is equivariant in both points. -/
  equivariant : ∀ (a b : G) (p q : P.E), P.proj p ∈ V →
    ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L (op a • p) (op b • q) v ξ ζ =
        L p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ)
  /-- The kernel is smooth off the diagonal. -/
  smooth : ∀ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s → IsParallelSection Θ W t →
    U ⊆ V → ∀ p₀ : M × M, ContDiffOn ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) p₀
        (kernelSectionForm L s t))
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩ (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹'
        {z | z.1 ∈ U ∧ z.2 ∈ W ∧ z.1 ≠ z.2})
  /-- The kernel gives `d* Δ⁻¹` at the points over the set. -/
  integral : ∀ (k : ℕ) (φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E)
    (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E),
    IsAdjointForm Θ φ → IsAdjointForm Θ ψ → IsTwistedLaplacian Θ g o φ ψ →
      IsTwistedCodiff Θ g o φ η →
      ∀ (p : P.E), P.proj p ∈ V → ∀ (ξ : E) (v : Fin k → EuclideanSpace ℝ (Fin 3)) (q : M → P.E),
        (∀ y, P.proj (q y) = y) →
          Jacobi.Diagram.IsIntegralOverConfigurations o
            (fun (y : Fin 1 → M) (u : Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) =>
              kernelPairing L ψ p (q (y 0)) ξ v fun i => u (0, i))
            (B (η p v) ξ)

/-- In the polar coordinates of the chart at `x₀` whose two points lie in `U`, the first in `V`,
the components of `L` along the section `s` extend smoothly to depth zero, where on two vectors
tangent to the face, the second vertical, they are minus the inner product times the angular
form. -/
def HasPolarExtensionOn (B : LinearMap.BilinForm ℝ E)
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i p => τ p
      (EuclideanSpace.single i 1)) univ)
    (x₀ : M) (U V : Set M) (s : M → P.E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ)) : Prop :=
  ∀ ξ ζ : E, ∃ F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ,
    ContDiffOn ℝ ∞ F {q ∈ chartPairDomain x₀ U | (chartPair x₀ q).1 ∈ V} ∧
    (∀ q ∈ chartPairDomain x₀ U, (chartPair x₀ q).1 ∈ V → 0 < q.2.1 →
      F q = Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀)
        (kernelComponent L s ξ ζ) q) ∧
    ∀ q ∈ chartPairDomain x₀ U, (chartPair x₀ q).1 ∈ V → q.2.1 = 0 →
      ∀ a b : PolarSpace, a.2.1 = 0 → b.2.1 = 0 → b.1 = 0 →
        F q ![a, b] = -(B ξ ζ * angularForm (fun q => Manifold.framedDirection x₀ τ (q.1, q.2.2))
          (polarConnection hτ x₀) q ![a, b])

end Gauge.AxelrodSinger

end
