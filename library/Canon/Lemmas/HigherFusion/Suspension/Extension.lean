/-
The inclusion of a braided delooping into module categories is monoidal.
-/
import Canon.Lemmas.HigherFusion.Suspension.Axioms
import Canon.Lemmas.HigherFusion.Suspension.Naturality

/-!
# The monoidal inclusion of a braided delooping

The inclusion of the delooping of a braided category `B` into its module categories is a monoidal
homomorphism for the structure of the delooping given by the braiding and that of the chosen
products: the multiplication compares the products and the identity the units.

## Main definitions

* `HigherFusion.Suspension.extension`: the monoidal homomorphism.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory TensorCat
open TensorCat.Suspension
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

variable (k : Type w) [Field k] (B : Type u) [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear

variable [IsMultifusion k Bᴹᵒᵖ]

/-- The inclusion of the delooping as a monoidal homomorphism. -/
def extension (P : Products.{w, v, u} k Bᴹᵒᵖ) :
    MonoidalHomomorphism (interchangeDelooping B) P.monoidalBicategory where
  toPseudofunctor := inclusion k B
  χ := chiEquiv P
  ι := Bicategory.Equivalence.id (regularObj k B)
  ω _ _ _ := omegaCell P
  ω_naturality := omegaCell_natural P
  γ _ := gammaCell P
  γ_naturality := gammaCell_natural P
  δ _ := deltaCell P
  δ_naturality := deltaCell_natural P
  hta1 := omegaCell_hta1 P
  hta2 := constraintCells_hta2 P

end HigherFusion.Suspension

end
