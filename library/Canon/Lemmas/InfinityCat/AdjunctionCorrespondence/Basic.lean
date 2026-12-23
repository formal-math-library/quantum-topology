/-
Adjunctions as fibrations over the 1-simplex.
-/
import Canon.InfinityCat.LeftModules.CartesianAssociatedFunctor
import Canon.InfinityCat.PresentableFibration
import Canon.Lemmas.InfinityCat.PrRLimits.ArrowNaturality

/-!
# Adjunctions as fibrations over the 1-simplex

An adjunction between infinity-categories `C` and `D` is a map `q : M ⟶ Δ[1]` that is a Cartesian
and a coCartesian fibration and has the fibres `C` and `D`.  The coCartesian edges give a functor
from `C` to `D` and the Cartesian ones a functor from `D` to `C`, and these are adjoint
(Lurie, *Higher topos theory*, Definition 5.2.2.1).

## Main definitions

* `InfinityCat.IsCoCartesianAssociatedFunctor p f F h₀ h₁`: `F` is the functor that the coCartesian
  edges of `p` over `f` give, `h₀` and `h₁` being equivalences to the fibres.
* `InfinityCat.AreAdjointFunctors F G`: `F` and `G` are associated to one adjunction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {X S C D : SSet.{u}}

/-- Let `h₀` and `h₁` be equivalences from infinity-categories `C` and `D` to the fibres of
`p : X ⟶ S` over the source `s` and the target `t` of an edge `f`.  A functor `F : C ⟶ D` is
*associated to the coCartesian fibration* `p`, `f`, `h₀` and `h₁` if some map from `C` times `Δ[1]`
to `X`, lying over `f`, is `h₀` at `0`, is `F` followed by `h₁` at `1`, and has a `p`-coCartesian
edge at every object of `C`.  This is the dual of `StatementNotions.IsCartesianAssociatedFunctor`.

See more: lurie-htt p.358 ; lurie-htt p.353 -/
def IsCoCartesianAssociatedFunctor (p : X ⟶ S) {s t : S _⦋0⦌} (f : Edge s t) (F : C ⟶ D)
    (h₀ : C ⟶ (fibre p s : SSet.{u})) (h₁ : D ⟶ (fibre p t : SSet.{u})) : Prop :=
  IsEquivalence h₀ ∧ IsEquivalence h₁ ∧ ∃ σ : C ⊗ Δ[1] ⟶ X,
    σ ≫ p = snd C Δ[1] ≫ yonedaEquiv.symm f.edge ∧
      ι₀ ≫ σ = h₀ ≫ (fibre p s).ι ∧ ι₁ ≫ σ = F ≫ h₁ ≫ (fibre p t).ι ∧
      ∀ c : C _⦋0⦌, IsCoCartesianEdge p (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ σ))

/-- `F : C ⟶ D` is left adjoint to `G : D ⟶ C` in the sense of Lurie: there is a map
`q : M ⟶ Δ[1]` that is both a Cartesian and a coCartesian fibration, with equivalences from `C` and
`D` to its fibres over `0` and `1`, such that `F` and `G` are associated to it.

See more: lurie-htt p.358 -/
def AreAdjointFunctors (F : C ⟶ D) (G : D ⟶ C) : Prop :=
  ∃ (M : SSet.{u}) (q : M ⟶ Δ[1]) (h₀ : C ⟶ (fibre q (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}))
    (h₁ : D ⟶ (fibre q (stdSimplex.obj₀Equiv.symm 1) : SSet.{u})),
    IsCartesianFibration q ∧ IsCoCartesianFibration q ∧
      IsCoCartesianAssociatedFunctor q intervalEdge F h₀ h₁ ∧
      StatementNotions.IsCartesianAssociatedFunctor q intervalEdge G h₀ h₁

end InfinityCat
