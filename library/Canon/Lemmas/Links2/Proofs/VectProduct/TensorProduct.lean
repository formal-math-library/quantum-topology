import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.LoopPoints
import Canon.Published2.VectProduct

/-!
# The tensor product as a product of the vector spaces with themselves

The proofs present the category of vector spaces over a field as the Deligne–Kelly product of itself
with itself, and with its braiding reverse, by the tensor product of vector spaces
(`BraidedDualizability.vectTensorProduct`, `BraidedDualizability.LevelOne.vectBopProduct`). These
are the official presentations.
-/

namespace Published2.Links.VectProduct

universe u

variable (k : Type u) [Field k]

/-- The presentation of `Vect` as `Vect ⊠ Vect` that the proofs use is the official one, for every
field. -/
theorem vectTensorProduct_eq :
    BraidedDualizability.vectTensorProduct k = Published2.VectProduct.product k :=
  rfl

/-- The presentation of `Vect` as the product of `Vect` with its braiding reverse that the proofs
use is the official one, for every field. -/
theorem vectBopProduct_eq :
    BraidedDualizability.LevelOne.vectBopProduct k = Published2.VectProduct.productBop k :=
  rfl

end Published2.Links.VectProduct
