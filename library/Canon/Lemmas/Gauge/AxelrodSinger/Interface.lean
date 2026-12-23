/-
Kernels on the blown-up pairs of points with the boundary value of a framing.
-/
import Canon.Gauge.LoopContribution
import Canon.Lemmas.Manifold3.KKT.Anomaly.TwistedForm
import Canon.Manifold.GravitationalChernSimons
import Canon.Manifold.Propagator

/-!
# Polar kernels

The propagator kernel of a flat connection is, on the blow-up of the diagonal, a smooth closed
form whose boundary value is the invariant inner product times the angular form of the metric,
plus a form `ρ` pulled back from the manifold.  The angular form is read in an orthonormal framing
`τ`: at the direction with coordinates `c` it is the solid angle of `c` plus
`-(1/4π) d ⟨c/|c|, A⟩`, with `A` the Levi-Civita connection of the frame as a vector valued
one-form acting by the cross product.

The invariance of the loop contributions only uses these properties of the kernel, which are
collected in `Gauge.AxelrodSinger.IsPolarKernel`.

## Main definitions

* `Gauge.AxelrodSinger.IsOrthonormalFraming`: a positive orthonormal smooth framing.
* `Gauge.AxelrodSinger.frameConnectionVector`: the connection of a frame as a vector.
* `Gauge.AxelrodSinger.angularForm`: solid angle plus transgression.
* `Gauge.AxelrodSinger.IsPolarKernel`: the properties.
* `Gauge.AxelrodSinger.HasZeroContraction`: the contraction of the diagonal part with the bracket
  vanishes.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Module
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Gauge.AxelrodSinger

/-- The parameters `(y, r, u)` of the polar coordinates at the diagonal. -/
abbrev PolarSpace : Type := (EuclideanSpace ℝ (Fin 3)) × ℝ × EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A smooth positive framing that is orthonormal for the metric `g`. -/
structure IsOrthonormalFraming
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) M)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) : Prop where
  /-- The fields are smooth. -/
  smooth : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i p => τ p
      (EuclideanSpace.single i 1)) univ
  /-- The framing carries the inner product to the metric. -/
  inner : ∀ p v w, g.inner p (τ p v) (τ p w) = ⟪v, w⟫
  /-- The framing is positive. -/
  positive : ∀ p, _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (τ p)
    ((Manifold.Orientation.euclidean 3).toFun 0) = o.toFun p

variable {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- The Levi-Civita connection of the metric making the frame orthonormal, as a vector valued
one-form acting by the cross product: its component `i` is `g (∇ e_(i+1), e_(i+2))`. -/
def frameConnectionVector (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x : M) :
    TangentSpace (𝓡 3) x →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ∑ i : Fin 3, ((ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
      (0 : Fin 1)).symm
    (Manifold.frameConnectionEntry he (i + 2) (i + 1) x)).smulRight (EuclideanSpace.single i 1)

/-- The solid angle of the direction `G` plus `-(1/4π) d ⟨G/|G|, α⟩`. -/
def angularForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (G : P → EuclideanSpace ℝ (Fin 3))
    (α : P → P →L[ℝ] EuclideanSpace ℝ (Fin 3)) (q : P) : P [⋀^Fin 2]→L[ℝ] ℝ :=
  (Manifold.solidAngleForm (G q)).compContinuousLinearMap (fderiv ℝ G q) +
    Manifold3.KKT.anomalyConstant • _root_.extDeriv (fun q =>
      ContinuousAlternatingMap.ofSubsingleton ℝ P ℝ (0 : Fin 1)
        ((innerSL ℝ (‖G q‖⁻¹ • G q)).comp (α q))) q

/-- The connection of the frame pulled back to the polar coordinates in the chart at `x₀`, by the
common place of the two points. -/
def polarConnection (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x₀ : M)
    (q : PolarSpace) : PolarSpace →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((frameConnectionVector he ((extChartAt (𝓡 3) x₀).symm q.1)).comp
    (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm q.1)
      ((extChartAt (𝓡 3) x₀).symm q.1))).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
          (ℝ × EuclideanSpace ℝ (Fin 3)))

/-- The pair of points with polar coordinates `q` in the chart at `x₀`. -/
def chartPair (x₀ : M) (q : PolarSpace) : M × M :=
  ((extChartAt (𝓡 3) x₀).symm (Manifold.polarMap q).1,
    (extChartAt (𝓡 3) x₀).symm (Manifold.polarMap q).2)

/-- The polar coordinates in the chart at `x₀` of pairs of points of `U`, the depth of either
sign. -/
def chartPairDomain (x₀ : M) (U : Set M) : Set PolarSpace :=
  {q | q.1 ∈ (extChartAt (𝓡 3) x₀).target ∧
    (Manifold.polarMap q).2 ∈ (extChartAt (𝓡 3) x₀).target ∧
    (chartPair x₀ q).1 ∈ U ∧ (chartPair x₀ q).2 ∈ U ∧ q.2.2 ≠ 0}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP)

/-- The two-form `L` on pairs of points with values in `ad P ⊠ ad P` is a **polar kernel** for the
framing `τ` with diagonal part `ρ`: it is equivariant, smooth, closed and odd under the exchange
at pairs of distinct points, and in polar coordinates at the diagonal, read in one parallel
section, it extends smoothly across depth zero, where on the vectors tangent to the face it is
`ρ` less the inner product times the angular form of the direction from the first point to the
second. -/
structure IsPolarKernel (B : LinearMap.BilinForm ℝ E)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i p => τ p
        (EuclideanSpace.single i 1)) univ)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) : Prop where
  /-- The kernel is equivariant in both points. -/
  equivariant : ∀ (a b : G) (p q : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)
      × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
    L (op a • p) (op b • q) v ξ ζ =
      L p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ)
  /-- The kernel is smooth off the diagonal. -/
  smooth : ∀ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s → IsParallelSection Θ W t →
    ∀ p₀ : M × M, ContDiffOn ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) ((𝓡 3).prod (𝓡 3)) p₀
        (kernelSectionForm L s t))
      ((extChartAt ((𝓡 3).prod (𝓡 3)) p₀).target ∩ (extChartAt ((𝓡 3).prod (𝓡 3)) p₀).symm ⁻¹'
        {z | z.1 ∈ U ∧ z.2 ∈ W ∧ z.1 ≠ z.2})
  /-- The kernel is closed off the diagonal. -/
  closed : ∀ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s → IsParallelSection Θ W t →
    ∀ z : M × M, z.1 ∈ U → z.2 ∈ W → z.1 ≠ z.2 →
      Manifold.extDeriv ((𝓡 3).prod (𝓡 3)) (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2)
        (kernelSectionForm L s t) z = 0
  /-- The kernel is odd under the exchange of the points with their indices. -/
  antisymm : ∀ p q : P.E, P.proj p ≠ P.proj q → ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 3)
      × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
    L q p (fun i => (v i).swap) ζ ξ = -L p q v ξ ζ
  /-- The diagonal part is equivariant. -/
  equivariant_rho : ∀ (a : G) (p : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
    ρ (op a • p) v ξ ζ = ρ p v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G a ζ)
  /-- The diagonal part is antisymmetric in the indices. -/
  antisymm_rho : ∀ (p : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      ρ p v ζ ξ = -ρ p v ξ ζ
  /-- The extension to depth zero and its value there. -/
  boundary : ∀ (x₀ : M) (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ ξ ζ : E,
    ∃ F : PolarSpace → PolarSpace [⋀^Fin 2]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ F (chartPairDomain x₀ U) ∧
      (∀ q ∈ chartPairDomain x₀ U, 0 < q.2.1 →
        F q = Manifold.pullback 𝓘(ℝ, PolarSpace) ((𝓡 3).prod (𝓡 3)) (chartPair x₀)
          (kernelComponent L s ξ ζ) q) ∧
      ∀ q ∈ chartPairDomain x₀ U, q.2.1 = 0 → ∀ a b : PolarSpace, a.2.1 = 0 → b.2.1 = 0 →
        F q ![a, b] =
          ρ (s (chartPair x₀ q).1)
              ![tangentCoordChange (𝓡 3) x₀ (chartPair x₀ q).1 (chartPair x₀ q).1 a.1,
                tangentCoordChange (𝓡 3) x₀ (chartPair x₀ q).1 (chartPair x₀ q).1 b.1] ξ ζ -
            B ξ ζ * angularForm (fun q => Manifold.framedDirection x₀ τ (q.1, q.2.2))
              (polarConnection hτ x₀) q ![a, b]

/-- The contraction of the family `ρ` of two-forms with the bracket, `∑ B b_a [b_c, b_d] ρ_cd`,
is zero in every orthonormal basis. -/
def HasZeroContraction (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : LinearMap.BilinForm ℝ E) (ρ : X → V [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) : Prop :=
  ∀ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i j, B (b i) (b j) = if i = j then 1 else 0) →
    ∀ (p : X) (v : Fin 2 → V) (a : Fin (finrank ℝ E)),
      ∑ c, ∑ d, Gauge.structureConstant I (G := G) B b a c d * ρ p v (b c) (b d) = 0

end Gauge.AxelrodSinger

end
