import Canon.CategoryTheory.Monoidal.Fusion.PivotalDimension
import Canon.Other.Proofs.Category.Pivotal

/-!
# Left and right quantum traces

In a monoidal category with right duals, the left quantum trace closes up a morphism `X ⟶ Xᘁᘁ`, and
the two definitions of the library are the same. The right quantum trace closes up a morphism
`V ⟶ ᘁᘁV` in `CategoryTheory.MonoidalCategory.rightQuantumTrace`, and a morphism `Xᘁᘁ ⟶ X` in
`Canon.rightQuantumTrace`. An object is the double left dual of its double right dual and the double
right dual of its double left dual, and the two right traces agree in both directions.

## Main results

* `Published.Links.QuantumTrace.leftQuantumTrace_eq`: the two left traces are equal.
* `Published.Links.QuantumTrace.rightQuantumTrace_eq`: the right trace of `Xᘁᘁ ⟶ X`.
* `Published.Links.QuantumTrace.rightQuantumTrace_doubleDualIso`: the right trace of `V ⟶ ᘁᘁV`, for
  every choice of left duals.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published.Links.QuantumTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The left quantum trace `Canon.leftQuantumTrace` is
`CategoryTheory.MonoidalCategory.leftQuantumTrace`: in a monoidal category with right duals, the two
are equal on every morphism from an object to its double dual. -/
theorem leftQuantumTrace_eq {X : C} (a : X ⟶ (Xᘁ)ᘁ) :
    Canon.leftQuantumTrace a = MonoidalCategory.leftQuantumTrace a :=
  rfl

/-- The right quantum trace `Canon.rightQuantumTrace` of a morphism `b : Xᘁᘁ ⟶ X` is its right
quantum trace `CategoryTheory.MonoidalCategory.rightQuantumTrace` as a morphism from `V = Xᘁᘁ` to
`ᘁᘁV`, where `Xᘁ` is the left dual of `Xᘁᘁ` and `X` is the left dual of `Xᘁ`. -/
theorem rightQuantumTrace_eq {X : C} (b : (Xᘁ)ᘁ ⟶ X) :
    letI : HasLeftDual (ᘁ((Xᘁ)ᘁ)) := hasLeftDualRightDual (X := X)
    Canon.rightQuantumTrace b = MonoidalCategory.rightQuantumTrace (V := (Xᘁ)ᘁ) b :=
  rfl

/-- If `X` is a left dual of `Y` and `Y` is a left dual of `Z`, then the double right dual of `X` is
isomorphic to `Z`. -/
def doubleDualIso (X Y Z : C) [ExactPairing X Y] [ExactPairing Y Z] : (Xᘁ)ᘁ ≅ Z :=
  letI : ExactPairing Xᘁ Z := exactPairingCongrLeft (rightDualIso (X := X) HasRightDual.exact ‹_›)
  rightDualIso (X := Xᘁ) HasRightDual.exact inferInstance

/-- The right quantum trace can be computed with any pair of left duals. -/
theorem rightQuantumTrace_comp {X Y Z : C} [h : ExactPairing X Y] [ExactPairing Y Z] (b : Z ⟶ X) :
    Canon.rightQuantumTrace ((doubleDualIso X Y Z).hom ≫ b) = η_ Y Z ≫ Y ◁ b ≫ ε_ X Y := by
  let i : Xᘁ ≅ Y := rightDualIso (X := X) HasRightDual.exact h
  let p : ExactPairing Xᘁ Z := exactPairingCongrLeft i
  have h₁ : η_ Xᘁ (Xᘁ)ᘁ ≫ Xᘁ ◁ (doubleDualIso X Y Z).hom = η_ Y Z ≫ i.inv ▷ Z := by
    refine (@coevaluation_comp_rightAdjointMate C _ _ Xᘁ Xᘁ ⟨Z⟩ _ (𝟙 Xᘁ)).trans ?_
    rw [id_whiskerRight, Category.comp_id]
    rfl
  have h₂ : i.inv ▷ X ≫ ε_ X Xᘁ = ε_ X Y := by
    refine (@rightAdjointMate_comp_evaluation C _ _ X X _ ⟨Y⟩ (𝟙 X)).trans ?_
    rw [whiskerLeft_id, Category.id_comp]
    rfl
  rw [Canon.rightQuantumTrace, whiskerLeft_comp, Category.assoc, reassoc_of% h₁,
    ← whisker_exchange_assoc, h₂]

/-- The right quantum trace `CategoryTheory.MonoidalCategory.rightQuantumTrace` of a morphism
`a : V ⟶ ᘁᘁV` is the right quantum trace `Canon.rightQuantumTrace` of `a`, read as a morphism from
the double right dual of `ᘁᘁV` to `ᘁᘁV`. This holds for every choice of the two left duals. -/
theorem rightQuantumTrace_doubleDualIso {V : C} [HasLeftDual V] [HasLeftDual (ᘁV)]
    (a : V ⟶ ᘁ(ᘁV)) :
    MonoidalCategory.rightQuantumTrace a =
      Canon.rightQuantumTrace ((doubleDualIso (ᘁ(ᘁV)) (ᘁV) V).hom ≫ a) :=
  (rightQuantumTrace_comp a).symm

end Published.Links.QuantumTrace
