/-
Associativity of homotopy fibre products in the two forms.
-/
import Canon.Lemmas.HigherCat.SegalPasting
import Canon.Published2.HomotopyFibreProduct.Associativity

/-!
# Associativity of homotopy fibre products

The two maps `HigherCat.hoPullback.assocHom` and `HigherCat.hoPullback.assocInv` between the
iterated homotopy fibre products of five spaces are the two directions of the official isomorphism
`Published2.HomotopyFibreProduct.assoc`.

## Main results

* `Published2.Links.FibreProductAssociativity.assoc_inv_eq`,
  `Published2.Links.FibreProductAssociativity.assoc_hom_eq`
-/

universe u

open CategoryTheory HigherCat

namespace Published2.Links.FibreProductAssociativity

variable {A B C D E : SSet.{u}} (f : A ⟶ B) (g : C ⟶ B) (h : C ⟶ D) (k : E ⟶ D)

/-- Rebracketing to the left is the inverse of the official isomorphism. -/
theorem assoc_inv_eq : (HomotopyFibreProduct.assoc f g h k).inv = hoPullback.assocHom f g h k := rfl

/-- Rebracketing to the right is the official isomorphism. -/
theorem assoc_hom_eq : (HomotopyFibreProduct.assoc f g h k).hom = hoPullback.assocInv f g h k := rfl

end Published2.Links.FibreProductAssociativity
