/-
Mates in a monoidal bicategory reverse the order of composites.
-/
import Canon.CategoryTheory.Bicategory.Pivotal
import Canon.Lemmas.Bicategory.HomotopyCategoryMonoidal

/-!
# Mates of composites

In a monoidal bicategory the right mate of `f ≫ g` is isomorphic to the right mate of `g` followed
by that of `f`, and so it is for left mates.  Both laws hold because the isomorphism classes of
1-cells form a monoidal category, in which a dual pair becomes an exact pairing and the classes of
the mates are the mates of the classes.

## Main results

* `MonoidalBicategory.DualPair.nonempty_rightMate_comp_iso`
* `MonoidalBicategory.DualPair.nonempty_leftMate_comp_iso`
-/

universe w v u

open CategoryTheory

section

open MonoidalCategory

/-- The left adjoint mate with the associator before the morphism. -/
theorem CategoryTheory.leftAdjointMate_eq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) :
    leftAdjointMate f = (λ_ _).inv ≫ η_ (ᘁX : C) X ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ f ▷ _ ≫
      _ ◁ ε_ _ _ ≫ (ρ_ _).hom := by
  rw [leftAdjointMate, associator_naturality_middle_assoc]

end

open Bicategory

namespace CategoryTheory.Bicategory.MonoidalBicategory.DualPair

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B} (P Q S : M.DualPair)

/-- The class of the first object of a dual pair has the class of the second one as left dual. -/
@[reducible]
def hasLeftDual : @HasLeftDual (Ho B) _ (Ho.monoidalCategory M) ⟨P.left⟩ :=
  letI := Ho.monoidalCategory M
  { leftDual := ⟨P.right⟩, exact := Ho.exactPairing P }

/-- The class of the second object of a dual pair has the class of the first one as right dual. -/
@[reducible]
def hasRightDual : @HasRightDual (Ho B) _ (Ho.monoidalCategory M) ⟨P.right⟩ :=
  letI := Ho.monoidalCategory M
  { rightDual := ⟨P.left⟩, exact := Ho.exactPairing P }

/-- The class of a right mate is the left adjoint mate of the class. -/
theorem homMk_rightMate (f : P.left ⟶ Q.left) :
    Ho.homMk (P.rightMate Q f) = @leftAdjointMate (Ho B) _ (Ho.monoidalCategory M) ⟨P.left⟩
      ⟨Q.left⟩ P.hasLeftDual Q.hasLeftDual (Ho.homMk f) :=
  (@leftAdjointMate_eq (Ho B) _ (Ho.monoidalCategory M) ⟨P.left⟩ ⟨Q.left⟩ P.hasLeftDual
    Q.hasLeftDual (Ho.homMk f)).symm

/-- The class of a left mate is the right adjoint mate of the class. -/
theorem homMk_leftMate (f : P.right ⟶ Q.right) :
    Ho.homMk (P.leftMate Q f) = @rightAdjointMate (Ho B) _ (Ho.monoidalCategory M) ⟨P.right⟩
      ⟨Q.right⟩ P.hasRightDual Q.hasRightDual (Ho.homMk f) :=
  rfl

/-- **The right mate of a composite** is isomorphic to the composite of the right mates in the
opposite order. -/
theorem nonempty_rightMate_comp_iso (f : P.left ⟶ Q.left) (g : Q.left ⟶ S.left) :
    Nonempty (P.rightMate S (f ≫ g) ≅ Q.rightMate S g ≫ P.rightMate Q f) := by
  let := Ho.monoidalCategory M
  let := P.hasLeftDual
  let := Q.hasLeftDual
  let := S.hasLeftDual
  refine Ho.nonempty_iso_of_homMk_eq ?_
  change _ = Ho.homMk (Q.rightMate S g) ≫ Ho.homMk (P.rightMate Q f)
  rw [homMk_rightMate, homMk_rightMate, homMk_rightMate]
  exact comp_leftAdjointMate (f := Ho.homMk f) (g := Ho.homMk g)

/-- **The left mate of a composite** is isomorphic to the composite of the left mates in the
opposite order. -/
theorem nonempty_leftMate_comp_iso (f : P.right ⟶ Q.right) (g : Q.right ⟶ S.right) :
    Nonempty (P.leftMate S (f ≫ g) ≅ Q.leftMate S g ≫ P.leftMate Q f) := by
  let := Ho.monoidalCategory M
  let := P.hasRightDual
  let := Q.hasRightDual
  let := S.hasRightDual
  refine Ho.nonempty_iso_of_homMk_eq ?_
  change _ = Ho.homMk (Q.leftMate S g) ≫ Ho.homMk (P.leftMate Q f)
  rw [homMk_leftMate, homMk_leftMate, homMk_leftMate]
  exact comp_rightAdjointMate (f := Ho.homMk f) (g := Ho.homMk g)

end CategoryTheory.Bicategory.MonoidalBicategory.DualPair
