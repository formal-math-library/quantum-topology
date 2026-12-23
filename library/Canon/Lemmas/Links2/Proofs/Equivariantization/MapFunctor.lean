/-
The functor of equivariantizations of the proofs and the official one.
-/
import Canon.Lemmas.TensorCat.Gauging.EquivariantMap
import Canon.TensorCat.Gauging.EquivariantFunctor

/-!
# Functors of equivariantizations

A functor `F` between categories with actions of `G`, with isomorphisms `e g : F T_g ≅ T'_g F`
compatible with the actions, gives the functor `TensorCat.Equivariant.mapFunctor` of the
equivariantizations.  The official `TensorCat.BraidedGCrossed.Hom.equivariantFunctor` is this
functor for the pairs `(F, e)` that are functors of braided `G`-crossed categories: those for which
`F` is a tensor functor that respects the gradings and the crossed braidings and the `e g` are
monoidal.

## Main statements

* `Published2.Links.Equivariantization.mapFunctor_eq_equivariantFunctor`: the functors agree.
* `Published2.Links.Equivariantization.mapFunctorMonoidal_eq`: so do their monoidal structures.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.Equivariantization

universe w w' v v' u u'

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}

/-- For every functor `(F, η)` of braided `G`-crossed categories, the functor of equivariantizations
of the proofs is the official one. -/
theorem mapFunctor_eq_equivariantFunctor (F : BraidedGCrossed.Hom S S') :
    Equivariant.mapFunctor (F := F.functor) (e := F.η) F.η_γ = F.equivariantFunctor :=
  rfl

/-- For every functor of braided `G`-crossed categories, the monoidal structure of the functor of
equivariantizations of the proofs is that of the official one. -/
theorem mapFunctorMonoidal_eq (F : BraidedGCrossed.Hom S S') :
    Equivariant.mapFunctorMonoidal (F := F.functor) (e := F.η) F.η_γ =
      F.equivariantFunctor_monoidal :=
  rfl

end Published2.Links.Equivariantization
