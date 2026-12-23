/-
An opmonoidal structure on the identity monad with two antipodes that is no bimonad.
-/
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Identity
import Canon.Lemmas.CategoryTheory.HopfMonadModels.Scalar

/-!
# The identity monad with negated comultiplication

On the category with one object and the signs as morphisms, the identity monad has an opmonoidal
structure whose comultiplication and counit are both `-1`. The identity satisfies the laws of a
left antipode and of a right antipode, and the monad is no bimonad: its unit does not respect the
comultiplication.

## Main statements

* `FurtherNotions.NegatedIdentity.nonempty_leftAntipode`,
  `FurtherNotions.NegatedIdentity.nonempty_rightAntipode`: there are antipodes on both sides.
* `FurtherNotions.NegatedIdentity.not_isBimonad`: the monad is no bimonad.
-/

namespace FurtherNotions.NegatedIdentity

open CategoryTheory MonoidalCategory CategoryTheory.Monad.HopfMonadSanity

/-- The only object is its own dual on both sides. -/
instance : RigidCategory Scalar where
  rightDual X :=
    { rightDual := X
      exact :=
        { coevaluation' := ⟨1⟩
          evaluation' := ⟨1⟩
          coevaluation_evaluation' := rfl
          evaluation_coevaluation' := rfl } }
  toLeftRigidCategory := inferInstance

/-- The identity monad, to carry the negated comultiplication. -/
def negated : Monad Scalar := identity Scalar

/-- The comultiplication and the counit `-1`. -/
instance negatedOplax : negated.toFunctor.OplaxMonoidal where
  η := ⟨-1⟩
  δ _ _ := ⟨-1⟩
  δ_natural_left f _ := Scalar.hom_ext (mul_comm _ f.val)
  δ_natural_right _ f := Scalar.hom_ext (mul_comm _ f.val)
  oplax_associativity _ _ _ := rfl
  oplax_left_unitality _ := rfl
  oplax_right_unitality _ := rfl

/-- The identity is a left antipode. -/
theorem nonempty_leftAntipode : Nonempty negated.LeftAntipode :=
  ⟨{ app := fun _ => ⟨1⟩
     evaluation := fun _ => rfl
     coevaluation := fun _ => rfl
     naturality := fun _ => Scalar.hom_ext (mul_comm _ _) }⟩

/-- The identity is a right antipode. -/
theorem nonempty_rightAntipode : Nonempty negated.RightAntipode :=
  ⟨{ app := fun _ => ⟨1⟩
     evaluation := fun _ => rfl
     coevaluation := fun _ => rfl
     naturality := fun _ => Scalar.hom_ext (mul_comm _ _) }⟩

/-- The unit does not respect the comultiplication. -/
theorem not_isBimonad : ¬ negated.IsBimonad := fun h => by
  have h' : (1 : ℤˣ) * -1 = 1 * 1 := congrArg Scalar.Mor.val (h.unit_δ ⟨⟩ ⟨⟩)
  exact absurd h' (by decide)

end FurtherNotions.NegatedIdentity
