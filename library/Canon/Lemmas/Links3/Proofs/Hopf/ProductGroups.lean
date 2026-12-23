import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.GroupSmash
import Canon.Lemmas.Links3.Proofs.Hopf.SmashProduct
import Canon.Published3.Hopf.SplitExtension

/-!
# Group algebras of direct and wreath products

The proof of finite generation presents the group algebras of a direct product and of a regular
wreath product with a finite group as smash products.  They are the official smash products.

## Main results

* `Published3.Links.ProductGroups.equiv_prod`: the direct product.
* `Published3.Links.ProductGroups.equiv_wreath`: the regular wreath product.
-/

universe u

open GarsideBaxter.FiniteGeneration

namespace Published3.Links.ProductGroups

variable (k : Type u) [Field k] (N Q : Type u) [Group N] [Group Q] [Fintype Q]

/-- **The group algebra of a direct product** is the same smash product in both forms. -/
theorem equiv_prod :
    SmashProduct.equiv (SmashData.prod k N Q) = Published3.SmashProduct.prod k := rfl

/-- **The group algebra of a regular wreath product** is the same smash product in both forms. -/
theorem equiv_wreath :
    SmashProduct.equiv (SmashData.wreath k N Q) = Published3.SmashProduct.wreath k := rfl

end Published3.Links.ProductGroups
