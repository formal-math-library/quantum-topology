import Canon.Published2.HolomorphicPolygon.Regular

/-!
# Polygons that are regular for smooth right-hand sides

In the proofs a holomorphic polygon is shown to be regular by solving the linearised equation
`D_u ξ = η` for smooth `η` with compact support, by a smooth infinitesimal deformation `ξ`.

## Main definitions

* `Published2.HolomorphicPolygon.IsSmoothlyRegular J P T x y u`
* `Published2.HolomorphicPolygon.IsSmoothlyTransverse J P T`
-/

open scoped Manifold ContDiff

open FloerAnalysis HeegaardFloer Metric

namespace Published2.HolomorphicPolygon

variable {d m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The holomorphic polygon `u` is *smoothly regular*: the linearised equation `D_u ξ = η` is
solvable by an infinitesimal deformation `ξ` for every smooth `η` with compact support in the open
disk. -/
def IsSmoothlyRegular
    (J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p)
    (P : PolygonVertices m) (T : Fin (m + 1) → Set X) (x : Fin m → X) (y : X)
    (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  IsHolomorphicPolygon 𝓘(ℝ, Fin d → ℂ) J P T x y u ∧
    ∀ η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (fun z => (⟨diskExtension u z, η z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ball 0 1) →
      (∃ r < 1, ∀ z, r < ‖z‖ → η z = 0) →
      ∃ ξ ∈ deformations P T (diskExtension u),
        ∀ z ∈ ball (0 : ℂ) 1, linearization J (diskExtension u) ξ z = η z

/-- All holomorphic polygons are smoothly regular. -/
def IsSmoothlyTransverse
    (J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p)
    (P : PolygonVertices m) (T : Fin (m + 1) → Set X) : Prop :=
  ∀ x y u, IsHolomorphicPolygon 𝓘(ℝ, Fin d → ℂ) J P T x y u → IsSmoothlyRegular J P T x y u

end Published2.HolomorphicPolygon
