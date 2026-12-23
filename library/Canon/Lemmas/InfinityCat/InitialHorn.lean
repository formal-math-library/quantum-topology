import Canon.InfinityCat.CoCartesian

/-!
# Lifting horns with a given first edge in one dimension

An edge is coCartesian when horns with that first edge lift in every dimension.  Edges with this
property in low dimensions only still detect the homotopy classes of maps out of them.

## Main definitions

* `InfinityCat.LiftsInitialHorn p n e`: horns `Λ[n + 2, 0]` with first edge `e` lift.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X S : SSet.{u}}

/-- The horns `Λ[n + 2, 0] ⟶ X` with first edge `e` have fillers over every filler of their
image under `p`. -/
def LiftsInitialHorn (p : X ⟶ S) (n : ℕ) (e : X _⦋1⦌) : Prop :=
  ∀ (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X) (τ : Δ[n + 2] ⟶ S),
    σ₀ ≫ p = Λ[n + 2, 0].ι ≫ τ → σ₀.app _ (hornInitialEdge n) = e →
      ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ

theorem IsCoCartesianEdge.liftsInitialHorn {p : X ⟶ S} {e : X _⦋1⦌} (he : IsCoCartesianEdge p e)
    (n : ℕ) : LiftsInitialHorn p n e :=
  he n

end InfinityCat
