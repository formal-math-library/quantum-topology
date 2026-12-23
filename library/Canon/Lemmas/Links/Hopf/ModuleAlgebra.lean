/-
Module algebras from the adjoint action of a Hopf algebra and from the action of a group.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Canon.Lemmas.Hopf.AdjointModuleAlgebra
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Two constructions of module algebras

* A Hopf algebra `A` acts on itself by the adjoint action `x ▷ y = ∑ x₁ y S(x₂)`, and the product
  and the unit of `A` are homomorphisms for this action.
* A group that acts on an algebra by automorphisms makes it a module algebra over its group algebra.

## Main definitions

* `Published.Links.Hopf.adjointModuleAlgebra R A`: the Hopf algebra `A` as a module algebra over
  itself.
* `Published.Links.Hopf.actionModuleAlgebra φ`: the module algebra of an action `φ` of a group.
* `Published.Links.Hopf.conjAction`: the group of order two acts on the complex numbers.
-/

namespace Published.Links.Hopf

open Coalgebra TensorProduct

section Adjoint

variable (R A : Type*) [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- A Hopf algebra `A` as a module algebra over itself, with the adjoint action. -/
noncomputable def adjointModuleAlgebra : Bialgebra.ModuleAlgebra R A A where
  act := AlgHom.ofLinearMap (_root_.Hopf.adjoint R)
    (LinearMap.ext fun y => _root_.Hopf.adjoint_one_left y)
    fun x x' => LinearMap.ext fun y => _root_.Hopf.adjoint_mul_left x x' y
  act_mul x y z := by
    change _root_.Hopf.adjoint R x (y * z) = _
    rw [_root_.Hopf.adjoint_mul_right]
    conv_rhs => rw [← (ℛ R x).eq]
    simp [TensorProduct.sum_tmul]
  act_one x := (_root_.Hopf.adjoint_one_right x).trans (Algebra.algebraMap_eq_smul_one _)

/-- The action of the adjoint module algebra. -/
@[simp]
theorem adjointModuleAlgebra_act (x y : A) :
    (adjointModuleAlgebra R A).act x y = _root_.Hopf.adjoint R x y := rfl

end Adjoint

section Group

variable {k A G : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Group G]

/-- An algebra on which a group acts by automorphisms, as a module algebra over the group
algebra. -/
noncomputable def actionModuleAlgebra (φ : G →* (A ≃ₐ[k] A)) :
    Bialgebra.ModuleAlgebra k (MonoidAlgebra k G) A where
  act := MonoidAlgebra.lift k (Module.End k A) G
    { toFun := fun g => (φ g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := fun g h => by rw [map_mul]; rfl }
  act_mul x a b := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, TensorProduct.add_tmul]
    | single g c => simp
  act_one x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_smul]
    | single g c => simp

/-- An element of the group acts by its automorphism. -/
@[simp]
theorem actionModuleAlgebra_act_of (φ : G →* (A ≃ₐ[k] A)) (g : G) (a : A) :
    (actionModuleAlgebra φ).act (MonoidAlgebra.of k G g) a = φ g a := by
  simp [actionModuleAlgebra]

/-- The group of order two acts on the complex numbers by conjugation. -/
noncomputable def conjAction : ℤˣ →* (ℂ ≃ₐ[ℝ] ℂ) where
  toFun u := if u = 1 then 1 else Complex.conjAe
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp
    · simp
    · rw [if_pos (show (-1 : ℤˣ) * -1 = 1 by decide), if_neg (show (-1 : ℤˣ) ≠ 1 by decide)]
      exact AlgEquiv.ext fun z => (Complex.conj_conj z).symm

/-- The generator sends the imaginary unit to its negative. -/
theorem conjAction_neg_one_I : conjAction (-1) Complex.I = -Complex.I := by
  simp [conjAction]

end Group

end Published.Links.Hopf
