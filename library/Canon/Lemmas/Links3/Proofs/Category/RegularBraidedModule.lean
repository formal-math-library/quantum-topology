import Canon.Other.Proofs.Lemmas.Category.BraidedModuleCategory
import Canon.Published3.Category.RegularBraidedModule

/-!
# A braided category as a braided module category over itself, on the left and on the right

In the proofs a braided monoidal category `A` acts on itself from the left, in the official notion
from the right. The left action of `A` is the right action of its monoidal opposite, and the loops
of the proof are the inverses of the official automorphisms.

## Main results

* `Published3.Links.RegularBraidedModule.aut_mop`: the two structures agree.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite

namespace Published3.Links.RegularBraidedModule

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- **The regular braided module category.** The official automorphism for the monoidal opposite of
`A` is the inverse of the loop of the proof. -/
theorem aut_mop (X m : A) :
    ((regularBraidedModule Aᴹᵒᵖ).aut (mop m) (mop X)).hom =
      ((Canon.BraidedModuleCategory.regular A).loop X m).inv.mop :=
  rfl

end Published3.Links.RegularBraidedModule
