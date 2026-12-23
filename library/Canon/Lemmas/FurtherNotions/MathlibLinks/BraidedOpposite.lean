import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# The braided opposite of an algebra of modules is the opposite algebra

Over a commutative ring the algebras in the symmetric category of modules are the algebras, by an
equivalence of Mathlib.  It carries the braided opposite to Mathlib's opposite algebra:
`FurtherNotions.exists_algEquiv_braidedOpposite`.
-/

open CategoryTheory MulOpposite

namespace FurtherNotions

universe u

/-- Agreement with Mathlib. For an algebra of modules over a commutative ring the braided opposite
is the opposite algebra, with the same elements. -/
theorem exists_algEquiv_braidedOpposite {R : Type u} [CommRing R] (C : Mon (ModuleCat.{u} R)) :
    ∃ e : ModuleCat.monModuleEquivalenceAlgebra.functor.obj (Mon.braidedOpposite C) ≃ₐ[R]
        (ModuleCat.monModuleEquivalenceAlgebra.functor.obj C)ᵐᵒᵖ,
      ∀ x : C.X, e x = op x :=
  ⟨AlgEquiv.ofLinearEquiv (opLinearEquiv R) rfl fun _ _ => rfl, fun _ => rfl⟩

end FurtherNotions
