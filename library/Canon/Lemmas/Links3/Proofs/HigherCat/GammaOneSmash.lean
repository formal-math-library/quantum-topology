import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.OneSmash
import Canon.Published2.SegalGamma.Smash

/-!
# The unit of the smash product of finite pointed sets

The inverse of the unit isomorphism `⟨1⟩ ∧ X ≅ X` that the proofs use is that of the official one.

## Main result

* `Published3.Links.GammaOneSmash.map_oneSmashIso_inv_app`.
-/

open CategoryTheory HigherCat.Bridge

namespace Published3.Links.GammaOneSmash

/-- **The unit isomorphism.** Its inverse is the one of the proofs. -/
theorem map_oneSmashIso_inv_app (n : HigherCat.SegalGamma) :
    toCanonGamma.map (Published2.SegalGamma.oneSmashIso.inv.app n) =
      Canon.SegalGamma.oneSmashInv (toCanonGamma.obj n) :=
  Canon.SegalGamma.Hom.ext (funext fun (i : Fin n) => (finSuccEquiv_succ _).trans (congrArg some
    (Fin.ext (by simp : (finProdFinEquiv ((0 : Fin 1), i)).val = i.val))))

end Published3.Links.GammaOneSmash
