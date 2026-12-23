/-
Categories linear over a polynomial ring.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Categories that are linear over a polynomial ring

A linear category with an endomorphism of its spaces of morphisms that is compatible with
composition is linear over the polynomials: the variable acts by the endomorphism.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.polynomialLinear`: the structure over the polynomial ring.

## Main results

* `FurtherTheorems.EtingofKazhdan.monoidalLinear_polynomialLinear`: it is compatible with a tensor
  product if the endomorphism is.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory
open scoped Polynomial

namespace FurtherTheorems.EtingofKazhdan

variable {k : Type*} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (s : ∀ X Y : C, (X ⟶ Y) →ₗ[k] (X ⟶ Y))

/-- An additive map that respects the scalars and commutes with an endomorphism respects the
action of the polynomials in the endomorphism. -/
theorem map_aeval {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (s : M →ₗ[k] M) (t : N →ₗ[k] N) (φ : M →ₗ[k] N) (h : ∀ m, φ (s m) = t (φ m)) (p : k[X])
    (m : M) : φ (Polynomial.aeval s p m) = Polynomial.aeval t p (φ m) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Module.End.mul_apply,
      Module.algebraMap_end_apply, map_smul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]

/-- The variable of the polynomial ring acts on the morphisms of a linear category by a given
endomorphism that is compatible with composition. -/
@[instance_reducible]
def polynomialLinear (hl : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), s X Y f ≫ g = s X Z (f ≫ g))
    (hr : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), f ≫ s Y Z g = s X Z (f ≫ g)) :
    Linear k[X] C where
  homModule X Y := Module.compHom (X ⟶ Y) (Polynomial.aeval (R := k) (s X Y)).toRingHom
  smul_comp X Y Z p f g := map_aeval (s X Y) (s X Z) (Linear.rightComp k X g) (fun f => hl f g) p f
  comp_smul X Y Z f p g := map_aeval (s Y Z) (s X Z) (Linear.leftComp k Z f) (fun g => hr f g) p g

variable (hl : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), s X Y f ≫ g = s X Z (f ≫ g))
  (hr : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), f ≫ s Y Z g = s X Z (f ≫ g))

/-- A polynomial acts by its value at the endomorphism. -/
theorem polynomialLinear_smul {X Y : C} (p : k[X]) (f : X ⟶ Y) :
    letI := polynomialLinear s hl hr
    p • f = Polynomial.aeval (s X Y) p f :=
  rfl

/-- The variable acts by the endomorphism. -/
theorem polynomialLinear_X_smul {X Y : C} (f : X ⟶ Y) :
    letI := polynomialLinear s hl hr
    (Polynomial.X : k[X]) • f = s X Y f := by
  rw [polynomialLinear_smul, Polynomial.aeval_X]

/-- Constants act as the scalars do. -/
theorem polynomialLinear_C_smul {X Y : C} (a : k) (f : X ⟶ Y) :
    letI := polynomialLinear s hl hr
    Polynomial.C a • f = a • f := by
  rw [polynomialLinear_smul, Polynomial.aeval_C, Module.algebraMap_end_apply]

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- If the endomorphism is compatible with the tensor product, the action of the polynomials is
too. -/
theorem monoidalLinear_polynomialLinear
    (hwl : ∀ (X : C) {Y Z : C} (f : Y ⟶ Z), X ◁ s Y Z f = s (X ⊗ Y) (X ⊗ Z) (X ◁ f))
    (hwr : ∀ {Y Z : C} (f : Y ⟶ Z) (X : C), s Y Z f ▷ X = s (Y ⊗ X) (Z ⊗ X) (f ▷ X)) :
    letI := polynomialLinear s hl hr
    MonoidalLinear k[X] C :=
  letI := polynomialLinear s hl hr
  { whiskerLeft_smul := fun X Y Z p f =>
      map_aeval (s Y Z) (s (X ⊗ Y) (X ⊗ Z))
        { toFun := fun f => X ◁ f
          map_add' := fun f g => MonoidalPreadditive.whiskerLeft_add f g
          map_smul' := fun a f => MonoidalLinear.whiskerLeft_smul X a f } (fun f => hwl X f) p f
    smul_whiskerRight := fun p Y Z f X =>
      map_aeval (s Y Z) (s (Y ⊗ X) (Z ⊗ X))
        { toFun := fun f => f ▷ X
          map_add' := fun f g => MonoidalPreadditive.add_whiskerRight f g
          map_smul' := fun a f => MonoidalLinear.smul_whiskerRight a f X } (fun f => hwr f X) p f }

end FurtherTheorems.EtingofKazhdan
