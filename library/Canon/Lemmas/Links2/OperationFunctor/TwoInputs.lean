/-
The functors of operations with two inputs.
-/
import Canon.Published2.OperationFunctor
import Mathlib.CategoryTheory.Functor.Currying

/-!
# The functors of operations with two inputs

A functor of two variables is usually given on a product of two categories, or as a functor to
functors. This is the official notion for families with two members.

## Main result

* `Published2.isOperationFunctor_bool_iff`
-/

universe v u

open CategoryTheory Bicategory

namespace Published2

section Pair

variable {A : Bool → Type*} [∀ b, Category (A b)]

/-- A family with two members is a pair. -/
theorem isEquivalence_eval_prod'_eval :
    ((Pi.eval A false).prod' (Pi.eval A true)).IsEquivalence where
  faithful := ⟨fun h => funext fun b => match b with
    | false => congrArg Prod.fst h
    | true => congrArg Prod.snd h⟩
  full := ⟨fun g => ⟨fun b => match b with
    | false => g.1
    | true => g.2, rfl⟩⟩
  essSurj := ⟨fun x => ⟨fun b => match b with
    | false => x.1
    | true => x.2, ⟨Iso.refl x⟩⟩⟩

end Pair

variable {B : Type*} [Bicategory B] (F : B ⥤ᵖ Cat.{v, u}) {X Y : B} {Z : Bool → B}

/-- **Operations with two inputs.** -/
theorem isOperationFunctor_bool_iff (ρ : ∀ b, X ⟶ Z b) (f : X ⟶ Y)
    (T : F.obj (Z false) ⥤ F.obj (Z true) ⥤ F.obj Y) :
    IsOperationFunctor F ρ f ((Pi.eval (fun b => F.obj (Z b)) false).prod' (Pi.eval _ true) ⋙
        Functor.uncurry.obj T) ↔
      ((F.map (ρ false)).toFunctor.prod' (F.map (ρ true)).toFunctor).IsEquivalence ∧
        Nonempty ((F.map (ρ false)).toFunctor.prod' (F.map (ρ true)).toFunctor ⋙
          Functor.uncurry.obj T ≅ (F.map f).toFunctor) := by
  let P := Functor.pi' fun b => (F.map (ρ b)).toFunctor
  let E := (Pi.eval (fun b => F.obj (Z b)) false).prod' (Pi.eval _ true)
  have hE : E.IsEquivalence := isEquivalence_eval_prod'_eval
  exact and_congr ⟨fun (_ : P.IsEquivalence) => inferInstanceAs (P ⋙ E).IsEquivalence,
    fun (_ : (P ⋙ E).IsEquivalence) => Functor.isEquivalence_of_comp_right P E⟩ Iff.rfl

end Published2
