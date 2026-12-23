import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.LeftAdjointableSquare

/-!
# The condition of a right adjointable square in a family of infinity-categories

## Main definition

* `InfinityCat.IsRightAdjointableSquare q τ`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

variable {X S : SSet.{u}}

/-- **A right adjointable square** of the family `q`, with sides `τ (0, -)` and `τ (1, -)` to push
forward along and `τ (-, 0)` and `τ (-, 1)` to pull back along: if the lower edges of a square of
`X` over it are Cartesian and the last side is coCartesian, so is the first. -/
def IsRightAdjointableSquare (q : X ⟶ S) (τ : Δ[1] ⊗ Δ[1] ⟶ S) : Prop :=
  ∀ σ : Δ[1] ⊗ Δ[1] ⟶ X, σ ≫ q = τ →
    (∀ i : Fin 2, SSet.IsCartesianEdge q (SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ σ))) →
    IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ σ)) →
    IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ σ))

end InfinityCat

end
