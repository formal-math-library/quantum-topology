import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.EvalConj
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# Graphs that slide along cups

* `FurtherTheory.GraphHQFT.GraphDiagram.eval_cup_tensor`: the cups of two rows side by side are
  nested.
* `FurtherTheory.GraphHQFT.GraphDiagram.eval_cup_slide`: a graph turns upside down where it slides
  along cups, and it does not matter to which side.
* `FurtherTheory.GraphHQFT.GraphDiagram.eval_closure`: a closure gives the trace.
-/

open CategoryTheory MonoidalCategory TensorCat
open RibbonDiagramB (dualRow)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.GraphDiagram

section Pure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A A' B B' : C} [ExactPairing A A']
  [ExactPairing B B']

/-- The coevaluation of a tensor product, one cup inside the other. -/
theorem tensor_coevaluation_right :
    η_ (A ⊗ B) (B' ⊗ A') = η_ A A' ≫ ((((ρ_ A).inv ≫ (𝟙 A ⊗ₘ η_ B B') ≫ (α_ A B B').inv) ⊗ₘ
      𝟙 A') ≫ (α_ (A ⊗ B) B' A').hom) := by
  rw [ExactPairing.tensor_coevaluation, id_tensorHom, tensorHom_id]
  monoidal

/-- A morphism whose mates agree slides along coevaluations in both directions into the same
morphism. -/
theorem coevaluation_slide [ExactPairing A' A] [ExactPairing B' B] {f : A ⟶ B} {f' : B' ⟶ A'}
    (hf : Pivotal.MatesAgree A A' B B' f)
    (h : η_ A A' ≫ (f ⊗ₘ 𝟙 A') = η_ B B' ≫ (𝟙 B ⊗ₘ f')) :
    η_ A' A ≫ (𝟙 A' ⊗ₘ f) = η_ B' B ≫ (f' ⊗ₘ 𝟙 B) := by
  rw [id_tensorHom, tensorHom_id] at h ⊢
  rw [CenterInduction.eq_rightMate_of_coevaluation _ _ _ _ f f' h.symm, hf]
  exact (Pivotal.coevaluation_leftMate _ _ _ _ f).symm

end Pure

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The cups of two rows side by side are nested. -/
theorem eval_cup_tensor {X X' Y Y' : Row S} (h : dualRow X = X') (h' : dualRow Y = Y') :
    (GraphDiagram.cup (X.tensor Y) (Y'.tensor X')
        (congrArg₂ FreeMonoidalCategory.tensor h' h)).eval =
      ((GraphDiagram.cup X X' h).comp <| (((GraphDiagram.strands (ρ_ X).inv).comp <|
        ((id X).tensor (.cup Y Y' h')).comp <| .strands (α_ X Y Y').inv).tensor (id X')).comp <|
          .strands (α_ (X.tensor Y) Y' X').hom).eval := by
  subst h h'
  exact @tensor_coevaluation_right C _ _ _ _ _ _ (rowPairing X) (rowPairing Y)

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- The pairing of two rows side by side. -/
theorem pairing_tensor {X X' Y Y' : Row S} (h : dualRow X = X') (h' : dualRow Y = Y') :
    pairing (X := X.tensor Y) (congrArg₂ FreeMonoidalCategory.tensor h' h) =
      @ExactPairing.tensor C _ _ _ _ _ _ (pairing h) (pairing h') := by
  subst h h'
  rfl

/-- The pairings of a row and its dual row are compatible with the pivotal structure. -/
theorem matesAgree_pairing : ∀ {X X' : Row S} (h : dualRow X = X') (h' : dualRow X' = X),
    @Pivotal.MatesAgree C _ _ ((rowFunctor S).obj X) ((rowFunctor S).obj X')
      ((rowFunctor S).obj X) (((rowFunctor S).obj X)ᘁ : C) (pairing h) (pairing h') _ _
        (𝟙 ((rowFunctor S).obj X))
  | .of (V, true), _, rfl, _ => CenterInduction.matesAgree_id V.obj (V.objᘁ : C)
  | .of (V, false), _, rfl, _ => PivotalCategoryB.matesAgree_id_rightDual V.obj
  | .unit, _, rfl, _ => PivotalCategoryB.matesAgree_id_unit
  | .tensor X Y, _, rfl, _ => by
    have h := @PivotalCategoryB.matesAgree_id_tensor C _ _ _ _ _ _ _ _ (pairing rfl)
      (pairing (dualRow_dualRow X)) (pairing rfl) (pairing (dualRow_dualRow Y))
        (matesAgree_pairing rfl (dualRow_dualRow X)) (matesAgree_pairing rfl (dualRow_dualRow Y))
    rw [← pairing_tensor, ← pairing_tensor] at h
    exact h

/-- **A graph turns upside down where it slides along cups, and it does not matter to which
side.** -/
theorem eval_cup_slide {X X' Y Y' : Row S} (hX : dualRow X = X') (hX' : dualRow X' = X)
    (hY : dualRow Y = Y') (hY' : dualRow Y' = Y) {f : GraphDiagram S X Y}
    {f' : GraphDiagram S Y' X'}
    (h : ((GraphDiagram.cup X X' hX).comp (f.tensor (id X'))).eval =
      ((GraphDiagram.cup Y Y' hY).comp ((id Y).tensor f')).eval) :
    ((GraphDiagram.cup X' X hX').comp ((id X').tensor f)).eval =
      ((GraphDiagram.cup Y' Y hY').comp (f'.tensor (id Y))).eval :=
  let _ := pairing hX
  let _ := pairing hX'
  let _ := pairing hY
  let _ := pairing hY'
  coevaluation_slide (PivotalCategoryB.matesAgree_of_matesAgree_id (matesAgree_pairing hX hX')
    (matesAgree_pairing hY hY') f.eval) h

/-- **The morphism of the closure of a diagram is the trace of its morphism.** -/
theorem eval_closure {X : Row S} (f : GraphDiagram S X X) :
    f.closure.eval = PivotalCategoryB.leftTrace f.eval := by
  let _ := pairing (rfl : dualRow X = _)
  let _ := pairing (dualRow_dualRow X)
  rw [PivotalCategoryB.leftTrace_eq,
    ← Pivotal.leftTrace_eq_of_matesAgree _ _ _ (matesAgree_pairing rfl (dualRow_dualRow X))]
  dsimp only [Pivotal.leftTrace]
  rw [← id_tensorHom]
  rfl

end FurtherTheory.GraphHQFT.GraphDiagram

end
