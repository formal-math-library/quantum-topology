/-
Families of polar kernels.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Interface
import Canon.Lemmas.Manifold3.KKT.Family

/-!
# Families of polar kernels

A family of polar kernels, the parameter a real number, is one two-form on `ℝ × (M × M)` with
values in `ad P ⊠ ad P`.  Its boundary data are a path of framings, an arbitrary one-form `α` on
`ℝ × M` with values in three-space, standing for the connection, and a diagonal part on `ℝ × M`
whose contraction with the bracket is zero.  The variation of the graph integrals along the
family is computed from these data alone.

## Main definitions

* `Gauge.AxelrodSinger.IsFamilyData`: the conditions on the framings and the one-form.
* `Gauge.AxelrodSinger.IsPolarFamily`: the families.
* `Gauge.AxelrodSinger.familySlice`: the form at one value of the parameter.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Module
open scoped Manifold ContDiff
open Manifold3.KKT (familyModel)

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A smooth path of positive framings and a smooth one-form on `ℝ × M` with values in
three-space. -/
structure IsFamilyData (o : Manifold.Orientation (𝓡 3) M)
    (τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The fields are smooth in the parameter and the point. -/
  smooth_framing : ∀ i : Fin 3, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 3).prod 𝓘(ℝ,
      EuclideanSpace ℝ (Fin 3))) ∞
    fun q : ℝ × M =>
      (⟨q.2, τ q.1 q.2 (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) M)
  /-- The framings are positive. -/
  positive : ∀ t p, _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (τ t p)
    ((Manifold.Orientation.euclidean 3).toFun 0) = o.toFun p
  /-- The one-form is smooth in charts. -/
  smooth_form : ∀ x₀ : M, ContDiffOn ℝ ∞
    (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => (α (z.1, (extChartAt (𝓡 3) x₀).symm z.2)).comp
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod
        ((tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z.2)
          ((extChartAt (𝓡 3) x₀).symm z.2)).comp (ContinuousLinearMap.snd ℝ ℝ
              (EuclideanSpace ℝ (Fin 3))))))
    (univ ×ˢ (extChartAt (𝓡 3) x₀).target)

/-- The differential of the place of the first point, with the parameter, in polar coordinates in
the chart at `x₀`. -/
def placeDifferential (x₀ : M) (q : ℝ × PolarSpace) : ℝ × PolarSpace →L[ℝ]
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ ℝ PolarSpace).prod
    ((tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm q.2.1)
      ((extChartAt (𝓡 3) x₀).symm q.2.1)).comp
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) (ℝ × EuclideanSpace ℝ (Fin 3))).comp
            (ContinuousLinearMap.snd ℝ ℝ PolarSpace)))

/-- The one-form of a family pulled back to the polar coordinates with parameter. -/
def familyConnection (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (x₀ : M) (q : ℝ × PolarSpace) : ℝ × PolarSpace →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (α (q.1, (extChartAt (𝓡 3) x₀).symm q.2.1)).comp (placeDifferential x₀ q)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP)

/-- The form of a family read along two sections. -/
def familySectionForm
    (Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (s t : M → P.E) :
    (z : ℝ × (M × M)) → TangentSpace familyModel z [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  fun z => Ω z.1 (s z.2.1) (t z.2.2)

/-- The component along `ξ ⊗ ζ` of a family read in one section. -/
def familyComponent
    (Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (s : M → P.E) (ξ ζ : E) :
    (z : ℝ × (M × M)) → TangentSpace familyModel z [⋀^Fin 2]→L[ℝ] ℝ :=
  fun z => ((ContinuousLinearMap.apply ℝ ℝ ζ).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ)).compContinuousAlternatingMap
      (Ω z.1 (s z.2.1) (s z.2.2))

/-- The kernel of the family at the value `t` of the parameter. -/
def familySlice
    (Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (t : ℝ) (p q : P.E) : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E
        →L[ℝ] E →L[ℝ] ℝ) :=
  (Ω t p q).compContinuousLinearMap (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)
      × EuclideanSpace ℝ (Fin 3)))

/-- The two-form `Ω` on the parameter and the pairs of points is a **polar family** for the data
`τ`, `α` with diagonal part `ρ`: it is equivariant, smooth, closed and odd under the exchange at
pairs of distinct points, its diagonal part has zero contraction with the bracket, and in polar
coordinates it extends smoothly across depth zero with value `ρ` less the inner product times the
angular form of the data. -/
structure IsPolarFamily (B : LinearMap.BilinForm ℝ E)
    (τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) :
    Prop where
  /-- The family is equivariant in both points. -/
  equivariant : ∀ (t : ℝ) (a b : G) (p q : P.E) (v : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 3)
      × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
    Ω t (op a • p) (op b • q) v ξ ζ =
      Ω t p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ)
  /-- The family is smooth off the diagonal. -/
  smooth : ∀ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s → IsParallelSection Θ W t →
    ∀ p₀ : ℝ × (M × M), ContDiffOn ℝ ∞
      (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2) familyModel p₀
        (familySectionForm Ω s t))
      ((extChartAt familyModel p₀).target ∩ (extChartAt familyModel p₀).symm ⁻¹'
        {z | z.2.1 ∈ U ∧ z.2.2 ∈ W ∧ z.2.1 ≠ z.2.2})
  /-- The family is closed off the diagonal. -/
  closed : ∀ (U W : Set M) (s t : M → P.E), IsParallelSection Θ U s → IsParallelSection Θ W t →
    ∀ z : ℝ × (M × M), z.2.1 ∈ U → z.2.2 ∈ W → z.2.1 ≠ z.2.2 →
      Manifold.extDeriv familyModel (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2)
        (familySectionForm Ω s t) z = 0
  /-- The family is odd under the exchange of the points with their indices. -/
  antisymm : ∀ (t : ℝ) (p q : P.E), P.proj p ≠ P.proj q →
    ∀ (v : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      Ω t q p (fun i => ((v i).1, (v i).2.swap)) ζ ξ = -Ω t p q v ξ ζ
  /-- The diagonal part is equivariant. -/
  equivariant_rho : ∀ (t : ℝ) (a : G) (p : P.E) (v : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 3)) (ξ ζ :
      E),
    ρ (t, op a • p) v ξ ζ = ρ (t, p) v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G a ζ)
  /-- The diagonal part is antisymmetric in the indices. -/
  antisymm_rho : ∀ (x : ℝ × P.E) (v : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      ρ x v ζ ξ = -ρ x v ξ ζ
  /-- The contraction of the diagonal part with the bracket is zero. -/
  zero_contraction : HasZeroContraction I G B ρ
  /-- The extension to depth zero and its value there. -/
  boundary : ∀ (x₀ : M) (U : Set M) (s : M → P.E), IsParallelSection Θ U s → ∀ ξ ζ : E,
    ∃ F : ℝ × PolarSpace → (ℝ × PolarSpace) [⋀^Fin 2]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ F (univ ×ˢ chartPairDomain x₀ U) ∧
      (∀ q : ℝ × PolarSpace, q.2 ∈ chartPairDomain x₀ U → 0 < q.2.2.1 →
        F q = Manifold.pullback 𝓘(ℝ, ℝ × PolarSpace) familyModel
          (fun w => (w.1, chartPair x₀ w.2)) (familyComponent Ω s ξ ζ) q) ∧
      ∀ q : ℝ × PolarSpace, q.2 ∈ chartPairDomain x₀ U → q.2.2.1 = 0 → ∀ a b : ℝ × PolarSpace,
        a.2.2.1 = 0 → b.2.2.1 = 0 →
        F q ![a, b] =
          ρ (q.1, s (chartPair x₀ q.2).1)
              ![placeDifferential x₀ q a, placeDifferential x₀ q b] ξ ζ -
            B ξ ζ * angularForm
              (fun q : ℝ × PolarSpace => Manifold.framedDirection x₀ (τ q.1) (q.2.1, q.2.2.2))
              (familyConnection α x₀) q ![a, b]

end Gauge.AxelrodSinger

end
