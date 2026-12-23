import Canon.Lemmas.Jacobi.Forest.Glue
import Canon.Published3.Jacobi.TreeProduct

/-!
# The product on the tree quotient

In the proofs an element of the algebra of Jacobi diagrams multiplies the tree quotient from the
left. This is the official product with the class of the element.

## Main results

* `Published3.Links.TreeProduct.stackQuot_eq_treeProduct`
-/

open Jacobi Jacobi.TangleSpace

namespace Published3.Links.TreeProduct

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)
  (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)

/-- **The stacking product on the tree quotient** with an element of the algebra on the left is the
official product with the class of this element. -/
theorem stackQuot_eq_treeProduct :
    stackQuot k κ hκ = treeProduct k κ hκ ∘ₗ (cyclePart k κ).mkQ :=
  rfl

end Published3.Links.TreeProduct
