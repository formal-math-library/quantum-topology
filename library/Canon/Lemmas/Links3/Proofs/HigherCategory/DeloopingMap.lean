import Canon.Lemmas.Links3.Proofs.HigherCat.GammaSpaces
import Canon.Lemmas.Links3.Proofs.HigherCategory.GammaDelooping
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.MonoidDuals
import Canon.Published3.SegalSpace.GammaObject

/-!
# Maps of deloopings

A map of diagrams on `Γ × (Δ^op)^n` induces a map of their deloopings.  The diagrams are the
functors from `Γ` to n-uple simplicial spaces, and this is the official map of deloopings.

## Main results

* `Published3.Links.DeloopingMap.deloopMap_eq`
-/

universe u

open CategoryTheory

namespace Published3.Links.DeloopingMap

/-- **The map of deloopings** that a map `F` of diagrams induces is the official one for the map of
functors from `Γ` that corresponds to `F`, under the equality of the deloopings. -/
theorem deloopMap_eq {n : ℕ} {A B : Canon.GammaSpace.{u} n} (F : A ⟶ B) :
    Canon.GammaSpace.deloopMap F ≫ eqToHom (deloop_eq_deloopingSpace B) =
      eqToHom (deloop_eq_deloopingSpace A) ≫
        GammaObject.deloopingMap ((GammaSpaces.gammaSpaceEquivalence n).functor.map F) := by
  refine NatTrans.ext (funext fun k => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Published3.Links.DeloopingMap
