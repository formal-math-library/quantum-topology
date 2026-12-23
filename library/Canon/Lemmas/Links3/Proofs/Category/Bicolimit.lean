import Canon.Other.Proofs.Category.Bicolimit
import Canon.Published2.Bicolimit

/-!
# Two definitions of bicolimits

The proofs define the cocones of a pseudofunctor by a constant pseudofunctor of their own. It is the
official one, and so are the functors to the categories of cocones that have to be equivalences.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Published3.Links.Bicolimit

variable {J : Type u₁} [Bicategory.{w₁, v₁} J] {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- The constant pseudofunctors are the same. -/
theorem constPseudofunctor_eq (D : B) :
    Canon.constPseudofunctor J D = Published2.Bicolimit.constant J D := rfl

/-- **The bicolimits are the same cocones.** -/
theorem isBicolimit_iff {F : J ⥤ᵖ B} {D : B} (σ : F ⟶ Canon.constPseudofunctor J D) :
    Canon.IsBicolimit σ ↔ Published2.Bicolimit.IsBicolimit (D := D) σ := Iff.rfl

end Published3.Links.Bicolimit
