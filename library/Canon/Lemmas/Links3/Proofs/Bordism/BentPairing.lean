/-
The pairing of the bent cylinder and the opposite of an extended surface.
-/
import Canon.Lemmas.Bordism.ExtendedDuality
import Canon.Published3.Bordism.DualityPairing

/-!
# The bent cylinder and the duality pairing

The proof that the bent cylinder pairs the spaces of a theory perfectly uses its own opposite of an
extended surface and its own pairing, as a bilinear map.  They are the official opposite and the
official duality pairing, which is a linear map on the tensor product.

## Main results

* `Published3.Links.BentPairing.opposite_eq`: the two opposites are equal.
* `Published3.Links.BentPairing.bentPairing_eq_curry`: the two pairings are equal.
-/

open scoped TensorProduct

noncomputable section

namespace Published3.Links.BentPairing

open BordismB

/-- The opposite of an extended surface in the proof is the official opposite. -/
theorem opposite_eq (S : ExtendedSurface) :
    ExtendedTQFTB.opposite S = Published3.ExtendedSurface.opposite S :=
  rfl

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]

/-- The pairing of the bent cylinder in the proof is the official duality pairing, read as a
bilinear map. -/
theorem bentPairing_eq_curry (Z : ExtendedTQFTB V) (S : ExtendedSurface) :
    Z.bentPairing S = TensorProduct.curry (ExtendedTQFT.dualityPairing Z S) :=
  rfl

/-- The values of the two pairings agree. -/
theorem bentPairing_apply (Z : ExtendedTQFTB V) (S : ExtendedSurface)
    (x : V (ExtendedTQFTB.opposite S)) (y : V S) :
    Z.bentPairing S x y = ExtendedTQFT.dualityPairing Z S (x ⊗ₜ[ℂ] y) :=
  rfl

end Published3.Links.BentPairing
