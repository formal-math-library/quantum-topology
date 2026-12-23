/-
The two forms of the Γ-space of a simplicial commutative monoid.
-/
import Canon.HigherCat.Duals.Witnesses.PicardDuals
import Canon.Published2.GammaMonoid

/-!
# The Γ-space of a simplicial commutative monoid

The Γ-set `HigherCat.gammaSet` of a commutative monoid is isomorphic to the official one,
`Published2.GammaMonoid.gammaSet`, by the identity on tuples (`gammaSetIso`).  So the Γ-space
`HigherCat.gammaSpace N` of a simplicial commutative monoid `N` is the official Γ-space
`Published2.GammaMonoid.gammaSpace`, with values regarded as simplicial spaces in no directions
(`gammaSpaceIso`), and the map of Γ-spaces `HigherCat.gammaSpace.map φ` is the value of the
official functor at `φ` (`gammaSpace_map`).
-/

universe u

open CategoryTheory HigherCat

namespace Published2.Links.HigherCat

/-- The Γ-set of a commutative monoid is the official one, by the identity on tuples. -/
def gammaSetIso : HigherCat.gammaSet.{u} ≅ GammaMonoid.gammaSet.{u} :=
  NatIso.ofComponents fun M => NatIso.ofComponents (fun m => Iso.refl (Fin m → M))
    fun {m k} f => by
      ext a
      refine funext fun j : Fin k => ?_
      change (∑ i : Fin m, if f.hom.toFun i.succ = j.succ then a i else 0) =
        ∑ i : Fin m with f.hom.toFun i.succ = j.succ, a i
      exact (Finset.sum_filter _ _).symm

/-- **The Γ-space of a simplicial commutative monoid is the official one**, with its values
regarded as simplicial spaces in no directions. -/
def gammaSpaceIso (N : SimplicialObject AddCommMonCat.{u}) :
    gammaSpace N ≅ GammaMonoid.gammaSpace.obj N ⋙ Functor.const _ :=
  Functor.isoWhiskerRight ((flipFunctor _ _ _).mapIso (Functor.isoWhiskerLeft N gammaSetIso)) _

/-- **The map of Γ-spaces of a map `φ` of simplicial commutative monoids is the value of the
official functor at `φ`.** -/
theorem gammaSpace_map {N N' : SimplicialObject AddCommMonCat.{u}} (φ : N ⟶ N') :
    gammaSpace.map φ ≫ (gammaSpaceIso N').hom =
      (gammaSpaceIso N).hom ≫ Functor.whiskerRight (GammaMonoid.gammaSpace.map φ) _ :=
  rfl

end Published2.Links.HigherCat
