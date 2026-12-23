/-
A Hopf algebra that is the smash product of a sub-bialgebra and a finite group.
-/
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Internal smash products

`A` is `K # kΓ` when a bialgebra map `ι : K → A` and a homomorphism `ρ` of `Γ` to the group-like
elements of `A` give a bijection `K^Γ → A`, `f ↦ ∑ g, ι (f g) * ρ g`, and conjugation by the
`ρ g` restricts to bialgebra endomorphisms of `K`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.SmashData`: the data `(ι, ρ, α)` with these properties.
-/

noncomputable section

namespace GarsideBaxter.FiniteGeneration

/-- The data presenting a bialgebra `A` as the smash product of `K` and a finite group `Γ`. -/
structure SmashData (k K A Γ : Type*) [Field k] [Ring K] [Bialgebra k K] [Ring A] [Bialgebra k A]
    [Group Γ] [Fintype Γ] where
  /-- The inclusion of `K`. -/
  incl : K →ₐc[k] A
  /-- The group-like elements of the group. -/
  point : Γ →* A
  /-- The points are group-like. -/
  isGroupLikeElem_point : ∀ g, IsGroupLikeElem k (point g)
  /-- The action of the group on `K`. -/
  act : Γ → (K →ₐc[k] K)
  /-- A point moves past `K` by the action. -/
  point_mul_incl : ∀ g a, point g * incl a = incl (act g a) * point g
  /-- `A` is free over `K` on the points. -/
  bijective : Function.Bijective fun f : Γ → K => ∑ g, incl (f g) * point g

end GarsideBaxter.FiniteGeneration
