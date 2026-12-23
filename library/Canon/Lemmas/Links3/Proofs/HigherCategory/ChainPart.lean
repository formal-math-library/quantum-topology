import Canon.Lemmas.Links3.Proofs.HigherCategory.ChainSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointComposite.Associativity

/-!
# Parts of chains through given objects

A map of ordinals `θ : ⦋b⦌ ⟶ ⦋a⦌` takes a chain through the objects `v 0, …, v a` to its part, a
chain through the objects `v' i = v (θ i)`. The isomorphism of the spaces of chains with the
official ones respects these maps.

## Main result

* `Published3.Links.ChainPart.chainPart_agreement`: the parts are the official restrictions.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace Published3.Links.ChainPart

open ChainSpace

/-- **The parts of chains along a map of ordinals** are the restrictions of chains. -/
theorem chainPart_agreement {n a b : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} (θ : ⦋b⦌ ⟶ ⦋a⦌)
    (v : Fin (a + 1) → X.Obj) (v' : Fin (b + 1) → X.Obj) (h : ∀ i, v' i = v (θ.toOrderHom i)) :
    Canon.MultiSimplicialSpace.chainPart (S := X) θ v v' h ≫ (chainSpaceIso v').hom =
      (chainSpaceIso v).hom ≫ SegalSpace.chainSpace.restrict θ fun i => (h i).symm := by
  obtain rfl : v' = v ∘ θ.toOrderHom := funext h
  exact chainRestrict_agreement θ v

end Published3.Links.ChainPart
