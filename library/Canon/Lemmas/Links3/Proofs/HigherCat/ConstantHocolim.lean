import Canon.Lemmas.CobordismGeneral.GeneralLinear.ConstantChains
import Canon.Published3.HigherCat.ConstantHocolim

/-!
# The homotopy colimit of a constant diagram

The proofs compare the homotopy colimit of a constant diagram of simplicial sets with its value and
with the product of the value and the nerve of the index category.  The second map is the official
comparison, and the first one is its first component.

## Main results

* `Published3.Links.ConstantHocolim.constHocolimProd_eq`: the map to the product.
* `Published3.Links.ConstantHocolim.constHocolimFst_eq`: the map to the value.
-/

open CategoryTheory CartesianMonoidalCategory CobordismGeneral

namespace Published3.Links.ConstantHocolim

universe u

variable (J : Type u) [SmallCategory J] (K : SSet.{u})

/-- The map to the product is the official comparison. -/
theorem constHocolimProd_eq : constHocolimProd J K = constantHocolimComparison J K :=
  rfl

/-- The map to the value of the diagram is the first component of the official comparison. -/
theorem constHocolimFst_eq :
    constHocolimFst J K = constantHocolimComparison J K ≫ fst K (nerve J) :=
  rfl

end Published3.Links.ConstantHocolim
