/-
Tensor products of morphisms in a monoidal preadditive category: signs and identifications.
-/
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Signs in tensor products of morphisms

In a monoidal preadditive category the tensor product of morphisms is additive in each variable,
so it commutes with negation and with multiples in each variable.  The identification of two
tensor products of objects along an equality of indices is the tensor product of the
identifications of the factors.
-/

namespace KhovanovB

universe u v w

open CategoryTheory MonoidalCategory

variable {B : Type v} [Category.{w} B] [MonoidalCategory B]

/-- The identification of `X i ⊗ Y i` with `X j ⊗ Y j` along an equality `i = j` is the tensor
product of the identifications of the two factors. -/
theorem eqToHom_tensorObj {J : Type u} (X Y : J → B) {i j : J} (h : i = j) :
    eqToHom (congrArg (fun i => X i ⊗ Y i) h) =
      eqToHom (congrArg X h) ⊗ₘ eqToHom (congrArg Y h) := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, tensorHom_id, id_whiskerRight]

variable [Preadditive B] [MonoidalPreadditive B] {W X Y Z : B}

/-- In a monoidal preadditive category, the tensor product of `f` with `-g` is the negative of the
tensor product of `f` with `g`. -/
theorem tensorHom_neg (f : W ⟶ X) (g : Y ⟶ Z) : f ⊗ₘ (-g) = -(f ⊗ₘ g) :=
  eq_neg_of_add_eq_zero_left (by
    rw [← MonoidalPreadditive.tensor_add, neg_add_cancel, MonoidalPreadditive.tensor_zero])

/-- In a monoidal preadditive category, the tensor product of `-f` with `g` is the negative of the
tensor product of `f` with `g`. -/
theorem neg_tensorHom (f : W ⟶ X) (g : Y ⟶ Z) : (-f) ⊗ₘ g = -(f ⊗ₘ g) :=
  eq_neg_of_add_eq_zero_left (by
    rw [← MonoidalPreadditive.add_tensor, neg_add_cancel, MonoidalPreadditive.zero_tensor])

/-- In a monoidal preadditive category, the tensor product of `-f` with `-g` is the tensor product
of `f` with `g`. -/
theorem neg_tensorHom_neg (f : W ⟶ X) (g : Y ⟶ Z) : (-f) ⊗ₘ (-g) = f ⊗ₘ g := by
  rw [neg_tensorHom, tensorHom_neg, neg_neg]

/-- In a monoidal preadditive category, the tensor product of `f` with the integer multiple `n • g`
is `n` times the tensor product of `f` with `g`. -/
theorem tensorHom_zsmul (f : W ⟶ X) (n : ℤ) (g : Y ⟶ Z) : f ⊗ₘ (n • g) = n • (f ⊗ₘ g) :=
  map_zsmul (AddMonoidHom.mk' (fun g : Y ⟶ Z => f ⊗ₘ g) (MonoidalPreadditive.tensor_add f)) n g

/-- In a monoidal preadditive category, the tensor product of the integer multiple `n • f` with `g`
is `n` times the tensor product of `f` with `g`. -/
theorem zsmul_tensorHom (n : ℤ) (f : W ⟶ X) (g : Y ⟶ Z) : (n • f) ⊗ₘ g = n • (f ⊗ₘ g) :=
  map_zsmul (AddMonoidHom.mk' (fun f : W ⟶ X => f ⊗ₘ g)
    fun f f' => MonoidalPreadditive.add_tensor f f' g) n f

end KhovanovB
