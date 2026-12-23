import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.CoreIdentification
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Complete `n`-fold Segal spaces as diagrams of simplicial sets

`HigherCat.InftyNCat n` is the full subcategory of the `n`-uple simplicial spaces on the complete
`n`-fold Segal spaces. The functor `CobordismGeneral.Models.segalValue n` that reads such a space as
a diagram of simplicial sets is the inclusion of this full subcategory.

## Main results

* `Published3.Links.segalValue_eq_ι`
-/

open CategoryTheory HigherCat CobordismGeneral.Models

namespace Published3.Links

/-- **The reading of complete `n`-fold Segal spaces as diagrams is the inclusion** of the full
subcategory that they form. -/
theorem segalValue_eq_ι (n : ℕ) :
    segalValue n = ObjectProperty.ι (IsCompleteNFoldSegal.{0} (n := n)) :=
  rfl

end Published3.Links
