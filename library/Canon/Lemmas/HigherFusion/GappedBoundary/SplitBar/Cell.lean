import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.TensorCat.TC.Presentation

/-!
# The cell underneath a 3-morphism

A 3-morphism of a 3-uple simplicial space lies over a cell of the level `(1, 1, 1)`.  Maps of such
spaces commute with taking the cell underneath, and when the levels have only constant paths the
cell determines the 3-morphism.

## Main definitions and results

* `HigherFusion.SplitBar.cell`: the cell underneath a 3-morphism.
* `HigherFusion.SplitBar.injective_cell`: with constant paths it determines the 3-morphism.
-/

namespace HigherFusion.SplitBar

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat TensorCat.TCPresentation

noncomputable section

/-- A map of uple spaces sends the arrows underneath to the arrows underneath. -/
theorem homSpaceMap_comp_homSpaceArrow {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)}
    (φ : X ⟶ Y) (x y : X.Obj) :
    homSpaceMap φ x y ≫ homSpaceArrow Y (objMap φ x) (objMap φ y) =
      homSpaceArrow X x y ≫ (curryMap φ).app (op ⦋1⦌) :=
  NatTrans.ext (funext fun k => homSpaceMap_app_comp_fst φ x y k)

variable {X Y : NUpleSimplicialSpace.{0} 3}

/-- A map of 3-uple spaces commutes with taking the 2-morphisms underneath. -/
theorem comp_doubleArrowMap (φ : X ⟶ Y) {a b : X.Obj} (f g : (oneHom X a b).Obj) :
    homSpaceMap (homSpaceMap φ a b) f g ≫ doubleArrowMap Y _ _ =
      doubleArrowMap X f g ≫ (curryMap ((curryMap φ).app (op ⦋1⦌))).app (op ⦋1⦌) := by
  unfold doubleArrowMap
  rw [← Category.assoc, homSpaceMap_comp_homSpaceArrow, Category.assoc, Category.assoc,
    ← NatTrans.comp_app, ← NatTrans.comp_app, ← curryMap_comp, ← curryMap_comp,
    homSpaceMap_comp_homSpaceArrow]

/-- The cell underneath a 3-morphism. -/
abbrev cell {a b : X.Obj} {f g : (oneHom X a b).Obj} (θ θ' : (twoHom X f g).Obj) :
    (twoHom X f g).homSpace θ θ' ⟶ ((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌ :=
  homSpaceArrow (twoHom X f g) θ θ' ≫ (curryMap (doubleArrowMap X f g)).app (op ⦋1⦌)

/-- A map of 3-uple spaces commutes with taking the cells underneath. -/
theorem comp_cell (φ : X ⟶ Y) {a b : X.Obj} {f g : (oneHom X a b).Obj}
    (θ θ' : (twoHom X f g).Obj) :
    homSpaceMap (homSpaceMap (homSpaceMap φ a b) f g) θ θ' ≫ cell _ _ =
      cell θ θ' ≫
        (curryMap ((curryMap ((curryMap φ).app (op ⦋1⦌))).app (op ⦋1⦌))).app (op ⦋1⦌) := by
  rw [← Category.assoc, homSpaceMap_comp_homSpaceArrow, Category.assoc, Category.assoc,
    ← NatTrans.comp_app, ← NatTrans.comp_app, ← curryMap_comp, ← curryMap_comp,
    comp_doubleArrowMap]

/-- With levels that have only constant paths a 3-morphism is determined by the cell underneath. -/
theorem injective_cell (hX : ∀ m, HasConstantPaths (X.obj m)) {a b : X.Obj}
    {f g : (oneHom X a b).Obj} (θ θ' : (twoHom X f g).Obj) :
    Function.Injective (objMap (cell θ θ')) := by
  have h1 : ∀ m, HasConstantPaths ((X.homSpace a b).obj m) :=
    NUpleSimplicialSpace.hasConstantPaths_homSpace X hX a b
  have h2 : ∀ m, HasConstantPaths ((twoHom X f g).obj m) :=
    NUpleSimplicialSpace.hasConstantPaths_homSpace _ h1 f g
  intro u v h
  refine hoPullback.fst_app_injective ((h2 _).tensor (h2 _)) _ _ ?_
  refine hoPullback.fst_app_injective ((h1 _).tensor (h1 _)) _ _ ?_
  exact hoPullback.fst_app_injective ((hX _).tensor (hX _)) _ _ h

end

end HigherFusion.SplitBar
