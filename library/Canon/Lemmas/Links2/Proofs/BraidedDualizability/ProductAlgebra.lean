import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.FreeAlgebra
import Canon.Published2.ProductAlgebra

/-!
# The product of two braided tensor categories as a central algebra

The proofs and the library each make a Deligne–Kelly product of a braided tensor category and of the
braiding reverse of another one into a central algebra.  The two central algebras are the same.

## Main result

* `Published2.Links.BraidedDualizability.productAlg_eq_centralAlg`
-/

universe u

namespace Published2.Links.BraidedDualizability

open PrTensor

/-- For every product `P` of `A` and of the braiding reverse of `B`, the central algebra of the
proofs is the official one. -/
theorem productAlg_eq_centralAlg {k : Type u} [Field k] {A B W : BrTensCat k}
    (P : BrTensCat.Product A B.bop W) :
    _root_.BraidedDualizability.TwoCells.productAlg P = ProductAlgebra.centralAlg P :=
  rfl

end Published2.Links.BraidedDualizability
