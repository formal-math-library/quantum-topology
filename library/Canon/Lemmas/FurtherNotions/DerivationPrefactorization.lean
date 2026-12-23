/-
Prefactorization algebras of differential algebras in characteristic two.
-/
import Canon.FieldTheory.Prefactorization
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.DualNumber
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Prefactorization algebras of differential algebras in characteristic two

In characteristic two the signs of a prefactorization algebra vanish, so a commutative algebra with
a derivation of square zero, taken in every degree and on every open subset, is one.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace FurtherNotions.PrefactorizationAlgebra

variable (X : Type) [TopologicalSpace X] {A : Type} [CommRing A] [Algebra (ZMod 2) A]

/-- The prefactorization algebra of a derivation `δ` of square zero of a commutative algebra over
the field with two elements: each value is the algebra in every degree, with differential `δ`. -/
def ofDerivation (δ : Derivation (ZMod 2) A A) (hδ : ∀ a, δ (δ a) = 0) :
    PrefactorizationAlgebra (ZMod 2) X :=
  have hu : ∀ (u : ℤˣ) (a : A), u • a = a := fun u a => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact one_smul _ a
    · have h : (2 : ZMod 2) • a = 0 := by
        rw [show (2 : ZMod 2) = 0 from rfl, zero_smul]
      rw [two_smul] at h
      exact (neg_one_smul ℤ a).trans (eq_neg_of_add_eq_zero_left h).symm
  let C : CochainComplex (ModuleCat (ZMod 2)) ℤ :=
    { X := fun _ => ModuleCat.of (ZMod 2) A
      d := fun p q => if p + 1 = q then ModuleCat.ofHom δ.toLinearMap else 0
      shape := fun _ _ h => if_neg h
      d_comp_d' := fun p q r hp hq => by
        rw [if_pos (show p + 1 = q from hp), if_pos (show q + 1 = r from hq)]
        ext a
        exact hδ a }
  have hd : ∀ (p : ℤ) (a : A), (C.d p (p + 1)).hom a = δ a := fun p a =>
    congrArg (fun f : ModuleCat.of (ZMod 2) A ⟶ ModuleCat.of (ZMod 2) A => f.hom a) (if_pos rfl)
  { obj := fun _ => C
    extend := fun _ => 𝟙 _
    extend_refl := fun _ => rfl
    extend_trans := fun _ _ => Category.id_comp _
    mul := fun _ _ _ _ _ _ _ => LinearMap.mul (ZMod 2) A
    one := (1 : A)
    d_mul := fun _ _ _ p q r _ a b => (hd r (a * b : A)).trans ((δ.leibniz (a : A) b).trans
      ((add_comm _ _).trans (congrArg₂ (· + ·)
        ((mul_comm b (δ a)).trans (congrArg (· * b) (hd p a).symm))
          ((hu _ _).trans (congrArg (a * ·) (hd q b))).symm)))
    extend_mul := fun _ _ _ _ _ _ _ _ _ _ => rfl
    mul_extend := fun _ _ _ _ _ _ _ _ _ _ _ => rfl
    mul_comm := fun _ _ _ _ _ _ _ a b => (mul_comm (a : A) b).trans (hu _ _).symm
    mul_assoc := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c => mul_assoc (a : A) b c
    one_mul := fun _ _ a => one_mul (a : A) }

/-- The derivation of the dual numbers over the field with two elements with `ε ↦ 1`. -/
def dualNumberDerivation : Derivation (ZMod 2) (DualNumber (ZMod 2)) (DualNumber (ZMod 2)) :=
  .mk' (LinearMap.toSpanSingleton _ _ 1 ∘ₗ TrivSqZeroExt.sndHom (ZMod 2) (ZMod 2)) fun a b => by
    ext
    · simp
      ring
    · simp [mul_comm b.snd, CharTwo.add_self_eq_zero]

/-- The Koszul complex `d ε = 1` in characteristic two. -/
def koszulTwo : PrefactorizationAlgebra (ZMod 2) Unit :=
  ofDerivation Unit dualNumberDerivation fun a => by ext <;> simp [dualNumberDerivation]

end FurtherNotions.PrefactorizationAlgebra
