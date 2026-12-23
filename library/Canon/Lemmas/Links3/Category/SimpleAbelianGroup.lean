import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Field.ZMod

/-!
# Cyclic groups of prime order are simple

The cyclic group of prime order is a simple object of the category of abelian groups.
-/

namespace Published3.SimpleAbelianGroup

open CategoryTheory

/-- The cyclic group of prime order is a simple object. -/
instance simple_zmod (p : ℕ) [Fact p.Prime] : Simple (ModuleCat.of ℤ (ZMod p)) :=
  have : IsSimpleModule ℤ (ZMod p) := isSimpleModule_iff_toSpanSingleton_surjective.2
    ⟨inferInstance, fun x hx y => ⟨((y * x⁻¹ : ZMod p).val : ℤ), by
      simpa using inv_mul_cancel_right₀ hx y⟩⟩
  simple_of_isSimpleModule

end Published3.SimpleAbelianGroup
