/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bicategory.Semistrict.PlanarTrace
import Canon.TensorCat.Pivotal
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# The left trace of a pivotal category is a loop in a bicategory

The proof that fusion 2-categories have a well defined spherical structure closes a
2-endomorphism of a 1-morphism up to a loop, by `CategoryTheory.Bicategory.loopTrace`.  The
official notion is the left trace `CategoryTheory.PivotalCategoryB.leftTrace` of a pivotal
category.  A monoidal category is a bicategory with one object, and there the left trace is the
loop around the coevaluation, corrected by the pivotal isomorphism, and the evaluation.  The same
holds in the monoidal category of the 1-endomorphisms of an object of any bicategory.  The loop is
more general: it is also defined for 1-morphisms between different objects.

## Main results

* `Published3.Links.LoopTrace.loopTrace_eq_leftTrace`: the left trace of an endomorphism of an
  object of a pivotal category, as a loop in the bicategory with one object.
* `Published3.Links.LoopTrace.leftTrace_eq_loopTrace`: the left trace of a 2-endomorphism of a
  1-endomorphism in a bicategory, as a loop.
-/

universe w v u

namespace Published3.Links.LoopTrace

open CategoryTheory MonoidalCategory PivotalCategoryB

/-- The left trace of an endomorphism `f` of `X` in a pivotal category is the loop of `f` in the
bicategory with one object, around the coevaluation of the dual of `X` followed by the inverse
pivotal isomorphism and the evaluation of `X`. -/
theorem loopTrace_eq_leftTrace {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] {X : C} (f : X ⟶ X) :
    Bicategory.loopTrace (B := MonoidalSingleObj C) (a := MonoidalSingleObj.star C)
        (b := MonoidalSingleObj.star C) (f := X) (g := (Xᘁ : C))
        (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (pivotalIso X).inv) (ε_ X (Xᘁ : C)) f =
      leftTrace f := by
  change (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (pivotalIso X).inv) ≫ (Xᘁ : C) ◁ f ≫
    ε_ X (Xᘁ : C) = _
  rw [leftTrace, whiskerLeft_comp, Category.assoc, Category.assoc]

/-- Let the 1-endomorphisms of an object `b` of a bicategory have duals and pivotal isomorphisms.
Then the left trace of a 2-endomorphism `f` of `X` in the monoidal category of 1-endomorphisms is
the loop of `f` around the coevaluation and the evaluation. -/
theorem leftTrace_eq_loopTrace {B : Type u} [Bicategory.{w, v} B] {b : B}
    [RightRigidCategory (EndMonoidal b)] [PivotalCategoryB (EndMonoidal b)] {X : EndMonoidal b}
    (f : X ⟶ X) :
    leftTrace f = Bicategory.loopTrace (B := B) (a := b) (b := b) (f := X)
      (g := (Xᘁ : EndMonoidal b))
      (η_ (Xᘁ : EndMonoidal b) ((Xᘁ : EndMonoidal b)ᘁ : EndMonoidal b) ≫
        (Xᘁ : EndMonoidal b) ◁ (pivotalIso X).inv) (ε_ X (Xᘁ : EndMonoidal b)) f := by
  rw [leftTrace, whiskerLeft_comp, Category.assoc, ← Category.assoc]
  rfl

end Published3.Links.LoopTrace
