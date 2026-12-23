/-
Bimodules that are tilting on both sides.
-/
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Two-sided tilting bimodules

A bimodule is tilting on both sides when on either side its projective dimension is finite, it has
no higher self-extensions, and the ring of the other side is its ring of endomorphisms. Deriving
the tensor product with such a bimodule ought to give an equivalence (Rickard, Miyashita).

## Main definitions

* `FloerLinks.Webster.IsTiltingBimodule`: the property.
-/

universe u

open MulOpposite CategoryTheory

namespace FloerLinks.Webster

variable (A B : Type u) [Ring A] [Ring B] (X : Type u) [AddCommGroup X] [Module A X]
  [Module Bᵐᵒᵖ X] [SMulCommClass A Bᵐᵒᵖ X] [SMulCommClass Bᵐᵒᵖ A X]

/-- `X` is tilting as a left and as a right module, with either ring the endomorphisms of `X` over
the other. -/
structure IsTiltingBimodule : Prop where
  /-- Finite projective dimension on the right. -/
  right_dimension : ∃ d, HasProjectiveDimensionLT (ModuleCat.of Bᵐᵒᵖ X) d
  /-- Finite projective dimension on the left. -/
  left_dimension : ∃ d, HasProjectiveDimensionLT (ModuleCat.of A X) d
  /-- No higher self-extensions on the right. -/
  right_ext : ∀ n : ℕ,
    Subsingleton (Abelian.Ext (ModuleCat.of Bᵐᵒᵖ X) (ModuleCat.of Bᵐᵒᵖ X) (n + 1))
  /-- No higher self-extensions on the left. -/
  left_ext : ∀ n : ℕ, Subsingleton (Abelian.Ext (ModuleCat.of A X) (ModuleCat.of A X) (n + 1))
  /-- The left ring is the endomorphisms over the right one. -/
  right_end : Function.Bijective fun a : A => DistribSMul.toLinearMap Bᵐᵒᵖ X a
  /-- The right ring is the endomorphisms over the left one. -/
  left_end : Function.Bijective fun b : Bᵐᵒᵖ => DistribSMul.toLinearMap A X b

end FloerLinks.Webster
