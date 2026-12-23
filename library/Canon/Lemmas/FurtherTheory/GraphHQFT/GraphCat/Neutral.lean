import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphCat.Crossing
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphCat.Pivotal
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Invariants
import Canon.Lemmas.Pivotal.CurlRibbon
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.TensorCat.PivotalTwistBalanced

/-!
# Coloured `G`-graphs between rows of degree `1`

A row of degree `1` crosses every row without a change of colours.

* `FurtherTheory.GraphHQFT.GraphCat.braidedCategory`: the graphs between rows of degree `1` form a
  braided category.
* `FurtherTheory.GraphHQFT.GraphCat.pivotalTwist_hom_app_hom`: its twist is the closure of a
  crossing.
* `FurtherTheory.GraphHQFT.GraphCat.coevaluation_twist`: the twist of a strand slides round a cup.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality leftDualPairing)
open RibbonDiagramB (dualRow)

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.GraphCat

section Pure

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [PivotalCategoryB D] {X : D}

attribute [local instance] leftDualPairing

/-- If both positive curls of an object of a braided pivotal category agree, the inverse of its
twist is the negative curl on the right. -/
theorem pivotalTwist_inv_app_eq_rightPartialTrace
    (h : Pivotal.rightPartialTrace X Xᘁ (β_ X X).hom = Pivotal.leftPartialTrace X Xᘁ (β_ X X).hom) :
    (pivotalTwist D pivotalIso pivotalIso_naturality).inv.app X =
      Pivotal.rightPartialTrace X Xᘁ (β_ X X).inv := by
  have h₁ := @pivotalTwist_hom_app_eq_rightPartialTrace D _ _ (reverseBraiding D) _ _ X
  have h₂ := @pivotalTwist_inv_app_eq_leftPartialTrace D _ _ (reverseBraiding D) _ _ X
  have h₃ := (pivotalTwist_hom_app_eq_rightPartialTrace X).trans (h.trans h₂.symm)
  rw [← cancel_epi ((pivotalTwist D pivotalIso pivotalIso_naturality).hom.app X),
    Iso.hom_inv_id_app]
  exact (Iso.inv_hom_id_app _ X).symm.trans (congrArg₂ (· ≫ ·) h₃.symm h₁)

/-- If both positive curls of an object of a braided pivotal category agree, the twist slides round
the cup. -/
theorem coevaluation_pivotalTwist
    (h : Pivotal.rightPartialTrace X Xᘁ (β_ X X).hom = Pivotal.leftPartialTrace X Xᘁ (β_ X X).hom) :
    η_ X Xᘁ ≫ (pivotalTwist D pivotalIso pivotalIso_naturality).hom.app X ▷ Xᘁ =
      η_ X Xᘁ ≫ X ◁ (pivotalTwist D pivotalIso pivotalIso_naturality).hom.app Xᘁ := by
  rw [← (isTwist_pivotalTwist D).rightMate_app_of_curl X Xᘁ
    (pivotalTwist_hom_app_eq_rightPartialTrace X).symm
      (pivotalTwist_inv_app_eq_rightPartialTrace h).symm]
  exact (Pivotal.coevaluation_rightMate X Xᘁ X Xᘁ _).symm

end Pure

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]

/-- The rows of degree `1`. -/
def neutral (S : BraidedGCrossed k G C) : ObjectProperty (GraphCat S) :=
  fun X => rowDegree X = 1

variable {S : BraidedGCrossed k G C}

instance : (neutral S).IsMonoidal where
  prop_unit := rfl
  prop_tensor _ _ hX hY := (congrArg₂ (· * ·) hX hY).trans (mul_one 1)

/-- A row of degree `1` crosses every row without a change of colours. -/
theorem moveRow_rowDegree {X : GraphCat S} (hX : neutral S X) (Y : Row S) :
    (moveRow S (rowDegree X)).obj Y = Y := by
  rw [show rowDegree X = 1 from hX, moveRow_one]

/-- A graph slides behind a row of degree `1`. -/
theorem whiskerLeft_crossing {X : GraphCat S} (hX : neutral S X) {Y Z : GraphCat S} (f : Y ⟶ Z) :
    X ◁ f ≫ (crossing X Z Z (moveRow_rowDegree hX Z)).hom =
      (crossing X Y Y (moveRow_rowDegree hX Y)).hom ≫ f ▷ X := by
  obtain ⟨T, rfl⟩ := exists_homMk f
  exact homMk_eq_iff.2 (GraphDiagram.isotopic_crossing_naturality_right X T _ _ T
    ((GraphDiagram.conj_congr hX T).trans (GraphDiagram.conj_one T)))

/-- A graph between rows of degree `1` slides in front of a row. -/
theorem whiskerRight_crossing {X Y : GraphCat S} (hX : neutral S X) (hY : neutral S Y) (f : X ⟶ Y)
    (Z : GraphCat S) :
    f ▷ Z ≫ (crossing Y Z Z (moveRow_rowDegree hY Z)).hom =
      (crossing X Z Z (moveRow_rowDegree hX Z)).hom ≫ Z ◁ f := by
  obtain ⟨T, rfl⟩ := exists_homMk f
  exact homMk_eq_iff.2 (.crossing_naturality_left T (hX.trans hY.symm) Z Z _ _)

/-- **The coloured `G`-graphs between rows of degree `1` form a braided category.** -/
instance braidedCategory : BraidedCategory (neutral S).FullSubcategory where
  braiding X Y :=
    (neutral S).isoMk (crossing X.obj Y.obj Y.obj (moveRow_rowDegree X.property Y.obj))
  braiding_naturality_right X Y Z f := by
    ext
    exact whiskerLeft_crossing X.property f.hom
  braiding_naturality_left {X Y} f Z := by
    ext
    exact whiskerRight_crossing X.property Y.property f.hom Z.obj
  hexagon_forward X Y Z := by
    ext
    exact homMk_eq_iff.2 (.crossing_tensor X.obj Y.obj Y.obj Z.obj Z.obj _ _)
  hexagon_reverse X Y Z := by
    ext
    exact homMk_eq_iff.2 (.tensor_crossing X.obj Y.obj Z.obj Z.obj Z.obj _ _ _)

/-- The dual of a row of degree `1` has degree `1`. -/
theorem neutral_rightDual (X : GraphCat S) (hX : neutral S X) : neutral S Xᘁ :=
  (rowDegree_dualRow X).trans ((congrArg (·⁻¹) hX).trans inv_one)

instance neutralRightRigidCategory : RightRigidCategory (neutral S).FullSubcategory :=
  (neutral S).rightRigidFullSubcategory neutral_rightDual

instance neutralPivotalCategory : PivotalCategoryB (neutral S).FullSubcategory :=
  (neutral S).pivotalFullSubcategory neutral_rightDual

/-- The twist of a row of degree `1` is the closure, on the right, of the crossing of the row with
itself. -/
theorem pivotalTwist_hom_app_hom (X : (neutral S).FullSubcategory) :
    ((pivotalTwist (neutral S).FullSubcategory pivotalIso pivotalIso_naturality).hom.app X).hom =
      homMk (GraphDiagram.rightClosure X.obj
        (.crossing X.obj X.obj X.obj (moveRow_rowDegree X.property X.obj))) := by
  rw [pivotalTwist_hom_app_eq_rightPartialTrace]
  exact rightPartialTrace_homMk _

/-- The inverse of the twist is the closure, on the left, of the opposite crossing. -/
theorem pivotalTwist_inv_app_hom (X : (neutral S).FullSubcategory) :
    ((pivotalTwist (neutral S).FullSubcategory pivotalIso pivotalIso_naturality).inv.app X).hom =
      homMk (GraphDiagram.leftClosure X.obj
        (.crossingInv X.obj X.obj X.obj (moveRow_rowDegree X.property X.obj))) := by
  rw [pivotalTwist_inv_app_eq_leftPartialTrace]
  exact leftPartialTrace_homMk _

/-- The twist of a strand of degree `1` slides round a cup. -/
theorem coevaluation_twist (V : Colour S) (hV : V.degree = 1) :
    let A : (neutral S).FullSubcategory := ⟨.of (V, true), hV⟩
    η_ A Aᘁ ≫ (pivotalTwist _ pivotalIso pivotalIso_naturality).hom.app A ▷ Aᘁ =
      η_ A Aᘁ ≫ A ◁ (pivotalTwist _ pivotalIso pivotalIso_naturality).hom.app Aᘁ := by
  intro A
  have h : V.move V.degree = V := by
    rw [hV]
    exact congrArg (fun a : G => ((a, V.2) : Colour S)) (one_mul V.1)
  refine coevaluation_pivotalTwist (ObjectProperty.hom_ext _ ?_)
  exact (rightPartialTrace_homMk _).trans ((homMk_eq_iff.2 (.turn_curl V V h)).trans
    (leftPartialTrace_homMk (.crossing A.obj A.obj A.obj
      (moveRow_rowDegree A.property A.obj))).symm)

end FurtherTheory.GraphHQFT.GraphCat

end
