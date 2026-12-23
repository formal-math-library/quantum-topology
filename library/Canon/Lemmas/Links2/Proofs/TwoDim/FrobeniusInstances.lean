import Canon.Lemmas.Frobenius.Basic
import Canon.Other.Proofs.Category.Frobenius.Basic
import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
import Mathlib.CategoryTheory.Monoidal.Internal.Module

/-!
# Commutative Frobenius algebras as rings

A commutative Frobenius algebra of the proofs is a commutative monoid and a comonoid among the
modules. The official library has a commutative ring with the structures of an algebra and of a
coalgebra. The underlying module of the first is an example of the second.

## Main results

* `Published2.Links.TwoDim.frobeniusAlgebraFrobenius`: a commutative Frobenius algebra of the proofs
  is a Frobenius algebra in the official sense.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct MonObj ComonObj ModuleCat.MonModuleEquivalenceAlgebra

noncomputable section

universe u

namespace Published2.Links.TwoDim

variable {k : Type u} [CommRing k] (C : Canon.CommFrobeniusAlgebra k)

/-- The ring of a commutative Frobenius algebra of the proofs. -/
abbrev commRingFrobenius : CommRing C.obj.X where
  mul_comm x y := by
    have : IsCommMonObj C.obj.X := C.property
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (IsCommMonObj.mul_comm C.obj.X))
      (x ⊗ₜ[k] y)).symm

/-- The coalgebra of a commutative Frobenius algebra of the proofs. -/
abbrev coalgebraFrobenius : Coalgebra k C.obj.X where
  comul := Δ[C.obj.X].hom
  counit := ε[C.obj.X].hom
  coassoc := congrArg ModuleCat.Hom.hom (ComonObj.comul_assoc C.obj.X).symm
  rTensor_counit_comp_comul := congrArg ModuleCat.Hom.hom (ComonObj.counit_comul C.obj.X)
  lTensor_counit_comp_comul := congrArg ModuleCat.Hom.hom (ComonObj.comul_counit C.obj.X)

attribute [local instance] commRingFrobenius coalgebraFrobenius

/-- The product of the ring is the multiplication. -/
theorem mul'_eq : LinearMap.mul' k C.obj.X = μ[C.obj.X].hom :=
  TensorProduct.ext' fun _ _ => rfl

/-- It is a Frobenius algebra in the official sense. -/
theorem frobeniusAlgebraFrobenius : FrobeniusAlgebra k C.obj.X where
  comul_comp_mul_eq_rTensor := by
    have := C.obj.isFrobenius
    rw [mul'_eq]
    exact congrArg ModuleCat.Hom.hom (Canon.IsFrobeniusObj.comul_right_mul C.obj.X).symm
  comul_comp_mul_eq_lTensor := by
    have := C.obj.isFrobenius
    rw [mul'_eq]
    exact congrArg ModuleCat.Hom.hom (Canon.IsFrobeniusObj.comul_left_mul C.obj.X).symm

attribute [local instance] frobeniusAlgebraFrobenius

/-- A commutative Frobenius algebra is finitely generated as a module. -/
theorem moduleFiniteFrobenius : Module.Finite k C.obj.X :=
  FrobeniusAlgebra.moduleFinite k C.obj.X

/-- A commutative Frobenius algebra is projective as a module. -/
theorem moduleProjectiveFrobenius : Module.Projective k C.obj.X :=
  FrobeniusAlgebra.moduleProjective k C.obj.X

end Published2.Links.TwoDim
