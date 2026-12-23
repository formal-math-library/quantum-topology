import Canon.FurtherTheory.GraphHQFT.GraphCat
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphCat.Duality
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.IsotopicConj

/-!
# Crossings in the category of coloured `G`-graphs

* `FurtherTheory.GraphHQFT.GraphCat.crossing`: the crossing of two rows, an isomorphism.
* `FurtherTheory.GraphHQFT.GraphCat.yang_baxter`: the third Reidemeister move.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.GraphCat

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C}

/-- The crossing of two rows, an isomorphism of the category of coloured `G`-graphs. -/
def crossing (X Y Y' : GraphCat S) (h : (moveRow S (rowDegree X)).obj Y = Y') : X ⊗ Y ≅ Y' ⊗ X where
  hom := homMk (.crossing X Y Y' h)
  inv := homMk (.crossingInv X Y Y' h)
  hom_inv_id := homMk_eq_iff.2 (.crossing_inv X Y Y' h)
  inv_hom_id := homMk_eq_iff.2 (.inv_crossing X Y Y' h)

/-- A row crosses two rows side by side one after the other. -/
theorem crossing_tensorObj (X Y Y' Z Z' : GraphCat S) (h : (moveRow S (rowDegree X)).obj Y = Y')
    (h' : (moveRow S (rowDegree X)).obj Z = Z') :
    (α_ X Y Z).hom ≫ (crossing X (Y ⊗ Z) (Y' ⊗ Z')
        (congrArg₂ FreeMonoidalCategory.tensor h h')).hom ≫ (α_ Y' Z' X).hom =
      (crossing X Y Y' h).hom ▷ Z ≫ (α_ Y' X Z).hom ≫ Y' ◁ (crossing X Z Z' h').hom :=
  homMk_eq_iff.2 (.crossing_tensor X Y Y' Z Z' h h')

/-- **The third Reidemeister move.** -/
theorem yang_baxter (X Y Y' Z Z₁ Z' Z'' : GraphCat S)
    (hXY : (moveRow S (rowDegree X)).obj Y = Y') (hYZ : (moveRow S (rowDegree Y)).obj Z = Z₁)
    (hXZ : (moveRow S (rowDegree X)).obj Z = Z') (hXZ₁ : (moveRow S (rowDegree X)).obj Z₁ = Z'')
    (hY'Z' : (moveRow S (rowDegree Y')).obj Z' = Z'') :
    (crossing X Y Y' hXY).hom ▷ Z ≫ (α_ Y' X Z).hom ≫ Y' ◁ (crossing X Z Z' hXZ).hom ≫
        (α_ Y' Z' X).inv ≫ (crossing Y' Z' Z'' hY'Z').hom ▷ X ≫ (α_ Z'' Y' X).hom =
      (α_ X Y Z).hom ≫ X ◁ (crossing Y Z Z₁ hYZ).hom ≫ (α_ X Z₁ Y).inv ≫
        (crossing X Z₁ Z'' hXZ₁).hom ▷ Y ≫ (α_ Z'' X Y).hom ≫ Z'' ◁ (crossing X Y Y' hXY).hom := by
  have h₁ := crossing_tensorObj X Y Y' Z Z' hXY hXZ
  have h₂ := crossing_tensorObj X Z₁ Z'' Y Y' hXZ₁ hXY
  have h₃ : X ◁ (crossing Y Z Z₁ hYZ).hom ≫ (crossing X (Z₁ ⊗ Y) (Z'' ⊗ Y')
        (congrArg₂ FreeMonoidalCategory.tensor hXZ₁ hXY)).hom =
      (crossing X (Y ⊗ Z) (Y' ⊗ Z') (congrArg₂ FreeMonoidalCategory.tensor hXY hXZ)).hom ≫
        (crossing Y' Z' Z'' hY'Z').hom ▷ X := by
    subst hXY hYZ hXZ hXZ₁
    exact homMk_eq_iff.2 (.crossing_naturality_right X (.crossing Y Z _ rfl))
  rw [← reassoc_of% h₁, Iso.hom_inv_id_assoc, ← reassoc_of% h₃, ← h₂, Iso.inv_hom_id_assoc]

end FurtherTheory.GraphHQFT.GraphCat

end
