import Canon.Lemmas.FurtherProofs.MultifusionClassification.Parity
import Mathlib.CategoryTheory.IsConnected

/-!
# A contractible category with an involution

The maps that take words in two letters to words with a sign are the endomorphisms of the object of
a category.  Its classifying space is contractible: a map of words can be applied behind the first
letter `true`, and this functor receives transformations from the identity and from a constant
functor.  The change of all signs is an involution of the identity functor without fixed morphisms.

## Main definitions

* `HigherFusion.SignedWords`: the category.
* `HigherFusion.SignedWords.signs`: the change of all signs.

## Main results

* `HigherFusion.SignedWords.zigzag_const`: natural transformations join the constant functor to the
  identity.
-/

universe u

open CategoryTheory

namespace HigherFusion

/-- The category with one object whose morphisms are the maps from words in two letters to words
with a sign. -/
inductive SignedWords : Type u
  /-- The object. -/
  | star

namespace SignedWords

instance : Category.{u} SignedWords.{u} where
  Hom _ _ := List Bool → List Bool × Parity.{u}
  id _ w := (w, 1)
  comp f g w := ((g (f w).1).1, (f w).2 * (g (f w).1).2)
  id_comp _ := funext fun _ => Prod.ext rfl (one_mul _)
  comp_id _ := funext fun _ => Prod.ext rfl (mul_one _)
  assoc _ _ _ := funext fun _ => Prod.ext rfl (mul_assoc _ _ _)

/-- The change of all signs. -/
def signs : IdInvolution SignedWords.{u} where
  app _ w := (w, Parity.odd)
  naturality _ := funext fun _ => Prod.ext rfl (mul_comm _ _)
  square _ := funext fun _ => Prod.ext rfl (Parity.mul_self _)

/-- A map of words, applied behind the first letter `true`. -/
def extend (f : List Bool → List Bool × Parity.{u}) : List Bool → List Bool × Parity.{u}
  | true :: w => (true :: (f w).1, (f w).2)
  | w => (w, 1)

/-- The functor that applies maps of words behind the first letter `true`. -/
def extension : SignedWords.{u} ⥤ SignedWords.{u} where
  obj X := X
  map f := extend f
  map_id _ := funext fun w => by rcases w with _ | ⟨_ | _, w⟩ <;> rfl
  map_comp _ _ := funext fun w => by
    rcases w with _ | ⟨_ | _, w⟩
    · exact Prod.ext rfl (one_mul _).symm
    · exact Prod.ext rfl (one_mul _).symm
    · rfl

/-- The constant functor and the identity have transformations to the extension. -/
theorem zigzag_const : Zigzag ((Functor.const SignedWords.{u}).obj star) (𝟭 SignedWords.{u}) := by
  let a : 𝟭 SignedWords.{u} ⟶ extension :=
    { app := fun _ w => (true :: w, 1)
      naturality := fun _ _ _ => funext fun _ => Prod.ext rfl (mul_comm _ _) }
  let b : (Functor.const SignedWords.{u}).obj star ⟶ extension :=
    { app := fun _ w => (false :: w, 1)
      naturality := fun _ _ _ => rfl }
  exact .of_hom_inv b a

end SignedWords

end HigherFusion
