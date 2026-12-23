import Canon.Lemmas.FurtherTheory.CrossedRibbon.Spherical
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Crossing

/-!
# Evaluations along other tracks

* `FurtherTheory.GraphHQFT.GraphDiagram.moveIso_tensor_moveDualIso_evaluation`: the comparisons of a
  colour and of its dual with their images under the action respect the evaluation of the pivotal
  structure.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u v₂ u₂

noncomputable section

namespace FurtherTheory.GraphHQFT.GraphDiagram

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- Morphisms to the unit object that correspond to each other under a monoidal functor. -/
theorem comp_ε_of_comp_η {A B : D} {X : C} {a : A ⟶ B} {m : B ⟶ F.obj X} {f : X ⟶ 𝟙_ C}
    {e : A ⟶ 𝟙_ D} (h : a ≫ m ≫ F.map f ≫ η F = e) : e ≫ ε F = (a ≫ m) ≫ F.map f := by
  simp [← h]

/-- Isomorphisms that carry the image of an evaluation to an evaluation carry the coevaluation to
the image of the coevaluation. -/
theorem coevaluation_tensorHom_μ {X Y : C} [ExactPairing X Y] {A B : D} [ExactPairing A B]
    (a : A ≅ F.obj X) (b : B ≅ F.obj Y)
    (h : ε_ A B ≫ ε F = ((b.hom ⊗ₘ a.hom) ≫ μ F Y X) ≫ F.map (ε_ X Y)) :
    η_ A B ≫ (a.hom ⊗ₘ b.hom) ≫ μ F X Y = ε F ≫ F.map (η_ X Y) := by
  let p := Functor.Monoidal.mapExactPairing F X Y
  have h' : ε_ A B = ((b.hom ⊗ₘ a.hom) ≫ μ F Y X) ≫ F.map (ε_ X Y) ≫ η F := by
    rw [← Category.assoc _ _ (η F), ← h]
    simp
  have hp : ((ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ F.obj X ◁ b.inv) ≫ a.inv ▷ B = η_ A B :=
    ExactPairing.coevaluation_eq_of_evaluation_eq
      (@exactPairingCongr D _ _ A (F.obj X) B (F.obj Y) p a b) inferInstance (by
        rw [h', MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc]
        rfl)
  rw [← hp]
  simp [MonoidalCategory.tensorHom_def]

end Functor

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  [RightRigidCategory C] [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- The comparisons for a colour and for its dual carry the image of the evaluation on the other
side to that evaluation. -/
theorem moveIso_tensor_moveDualIso_evaluation (g : G) (hF : IsPivotalFunctor (S.action.F g))
    (V : Colour S) :
    ((V.moveIso g).hom ⊗ₘ (V.moveDualIso g).hom) ≫ μ (S.action.F g) V.obj (V.objᘁ : C) ≫
        (S.action.F g).map (ε_ (V.objᘁ : C) V.obj) ≫ η (S.action.F g) =
      ε_ ((V.move g).objᘁ : C) (V.move g).obj := by
  have h₁ := moveDualIso_hom_evaluation g V
  have h₂ := CrossedRibbon.mapRightDualIso_evaluation hF V.obj
  have h₃ := mapRightDualIso_hom_evaluation (S.action.F g) V.obj
  have h₄ : (V.moveDualIso g).hom ≫ (mapRightDualIso (S.action.F g) V.obj).hom =
      Pivotal.rightMate _ _ _ _ (V.moveIso g).inv := by
    refine whiskerRight_comp_evaluation_injective ?_
    dsimp only
    rw [Pivotal.rightMate_evaluation, ← h₁, comp_whiskerRight, Category.assoc, h₃]
    simp [mapEvaluation, MonoidalCategory.tensorHom_def']
  have h₅ := Pivotal.leftMate_evaluation _ (((S.action.F g).obj V.obj)ᘁ : C) _
    ((V.move g).objᘁ : C) (V.moveIso g).inv
  rw [← h₂, MonoidalCategory.tensorHom_def, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h₄, PivotalCategoryB.matesAgree, h₅]
  simp

end FurtherTheory.GraphHQFT.GraphDiagram

end
