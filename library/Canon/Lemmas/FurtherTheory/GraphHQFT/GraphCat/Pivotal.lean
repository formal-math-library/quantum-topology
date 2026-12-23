import Canon.Lemmas.CategoryTheory.KaroubiPivotal
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphCat.Duality
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.OfRibbon

/-!
# The pivotal structure of the category of coloured `G`-graphs

* `FurtherTheory.GraphHQFT.GraphCat.pivotalCategory`: the category of coloured `G`-graphs is
  pivotal.  The dual of a row is the dual row, with cups and caps on both sides.
* `FurtherTheory.GraphHQFT.GraphCat.rightPartialTrace_homMk`: the partial traces are closures.
-/

open CategoryTheory MonoidalCategory TensorCat
open RibbonDiagramB (dualRow)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.GraphCat

section Pairings

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {X X' : D}

/-- Dualities between two objects, on both sides, with the same coevaluations turn the identity
upside down in the same way. -/
theorem matesAgree_id_of_coevaluation_eq {p q : ExactPairing X X'} {p' q' : ExactPairing X' X}
    (h : @ExactPairing.coevaluation _ _ _ X X' p = @ExactPairing.coevaluation _ _ _ X X' q)
    (h' : @ExactPairing.coevaluation _ _ _ X' X p' = @ExactPairing.coevaluation _ _ _ X' X q') :
    @Pivotal.MatesAgree _ _ _ X X' X X' p p' q q' (𝟙 X) := by
  have h₁ := @CenterInduction.eq_rightMate_of_coevaluation _ _ _ X X' X X' p q (𝟙 X) (𝟙 X')
    (by simp [h])
  have h₂ := @CenterInduction.eq_leftMate_of_coevaluation _ _ _ X X' X X' p' q' (𝟙 X) (𝟙 X')
    (by simp [h'])
  exact h₁.symm.trans h₂

/-- A duality of two objects is determined by its coevaluation and its evaluation. -/
theorem exactPairing_ext {p q : ExactPairing X X'} (h : p.coevaluation' = q.coevaluation')
    (h' : p.evaluation' = q.evaluation') : p = q := by
  cases p
  cases q
  cases h
  cases h'
  rfl

end Pairings

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C}

/-- The cups of two rows side by side are nested. -/
theorem coevaluation_tensor {X X' Y Y' : GraphCat S} (h : dualRow X = X') (h' : dualRow Y = Y') :
    @ExactPairing.coevaluation _ _ _ (X ⊗ Y) (Y' ⊗ X')
        (pairing (congrArg₂ FreeMonoidalCategory.tensor h' h)) =
      @ExactPairing.coevaluation _ _ _ (X ⊗ Y) (Y' ⊗ X')
        (@ExactPairing.tensor _ _ _ X Y X' Y' (pairing h) (pairing h')) :=
  (homMk_eq_iff.2 (.cup_tensor X X' Y Y' h h')).trans
    (@GraphDiagram.tensor_coevaluation_right _ _ _ X X' Y Y' (pairing h) (pairing h')).symm

/-- The dual of a row is the dual row. -/
instance rightRigidCategory : RightRigidCategory (GraphCat S) where
  rightDual X := { rightDual := dualRow X, exact := pairing rfl }

/-- The dual row is also a dual on the other side, and this makes the category of coloured
`G`-graphs pivotal. -/
instance pivotalCategory : PivotalCategoryB (GraphCat S) :=
  .ofMatesAgree (fun X => pairing (dualRow_dualRow X))
    (fun f => matesAgree rfl (dualRow_dualRow _) rfl (dualRow_dualRow _) f) fun X Y =>
      matesAgree_id_of_coevaluation_eq (coevaluation_tensor rfl rfl)
        (coevaluation_tensor (dualRow_dualRow Y) (dualRow_dualRow X))

/-- The duality on the other side is that of the pivotal structure. -/
theorem leftDualPairing_eq (X : GraphCat S) :
    PivotalCategoryB.leftDualPairing X = pairing (dualRow_dualRow X) :=
  exactPairing_ext
    (PivotalCategoryB.coevaluation_comp_whiskerLeft_rightDualIso_inv
      (pairing (dualRow_dualRow X)) _)
    (PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation (pairing (dualRow_dualRow X)))

/-- The partial trace on the right is the closure on the right. -/
theorem rightPartialTrace_homMk {X Y Z : GraphCat S}
    (f : GraphDiagram S (FreeMonoidalCategory.tensor X Z) (FreeMonoidalCategory.tensor Y Z)) :
    @Pivotal.rightPartialTrace _ _ _ Z Zᘁ _ (PivotalCategoryB.leftDualPairing Z) X Y (homMk f) =
      homMk (GraphDiagram.rightClosure Z f) := by
  rw [leftDualPairing_eq]
  exact (@rightPartialTrace_eq_comp _ _ _ Z (dualRow Z) (pairing rfl)
    (pairing (dualRow_dualRow Z)) X Y (homMk f)).symm

/-- The partial trace on the left is the closure on the left. -/
theorem leftPartialTrace_homMk {X Y Z : GraphCat S}
    (f : GraphDiagram S (FreeMonoidalCategory.tensor Z X) (FreeMonoidalCategory.tensor Z Y)) :
    @Pivotal.leftPartialTrace _ _ _ Z Zᘁ _ (PivotalCategoryB.leftDualPairing Z) X Y (homMk f) =
      homMk (GraphDiagram.leftClosure Z f) := by
  rw [leftDualPairing_eq]
  exact (@leftPartialTrace_eq_comp _ _ _ Z (dualRow Z) (pairing rfl)
    (pairing (dualRow_dualRow Z)) X Y (homMk f)).symm

end FurtherTheory.GraphHQFT.GraphCat

end
