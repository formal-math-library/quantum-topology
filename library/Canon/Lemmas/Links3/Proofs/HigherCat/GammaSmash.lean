import Canon.Lemmas.Links3.Proofs.SegalSpace.GammaObject
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Smash
import Canon.Published2.SegalGamma.Smash

/-!
# The smash product of finite pointed sets

The proofs record a pointed map between the sets `⟨m⟩` by its values away from the base point. In
this form their smash product is the official one.

## Main results

* `Published3.Links.GammaSmash.smash_comp_toCanonGamma`: the two smash products agree.
-/

open CategoryTheory HigherCat.Bridge InfinityCat

namespace Published3.Links.GammaSmash

/-- **The smash product.** The two smash products of finite pointed sets agree. -/
theorem smash_comp_toCanonGamma : Published2.SegalGamma.smash ⋙ toCanonGamma =
    toCanonGamma.prod toCanonGamma ⋙ Canon.SegalGamma.smash := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Canon.SegalGamma.Hom.ext (funext fun i => ?_)
  refine (UnderlyingEm.toCanonGamma_map_gammaHom _ _).trans ?_
  exact congrArg₂ (fun p q => p.bind fun u => q.map fun v => finProdFinEquiv (u, v))
    (GammaObject.ofGamma_map_apply f.1 _) (GammaObject.ofGamma_map_apply f.2 _)

end Published3.Links.GammaSmash
