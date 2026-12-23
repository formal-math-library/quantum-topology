import Canon.HigherFusion.FusionTwo.ModuleCells
import Canon.Lemmas.Bicategory.ChaoticSkew

/-!
# Module endofunctors in a chaotic bicategory

The chaotic bicategory of the skew sum `x ⋆ y = 2x + y + 1` acts on itself. Every element is the
component of `χ` for a module 2-functor over a pseudofunctor that acts on 1-cells by any function,
and every element is the component of a module transformation between two of them, so that
composites show the order and the number of their factors.

## Main definitions

* `HigherFusion.ChaoticEndo.endo φ x`: the module 2-functor with `φ` on 1-cells and `χ = x`.
* `HigherFusion.ChaoticEndo.trans x`: a module transformation with component `x`.
-/

namespace HigherFusion.ChaoticEndo

open CategoryTheory Bicategory ChaoticSymmetric
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- The bicategory with one object and the skew sum as composition. -/
abbrev Skew := MonoidalSingleObj (ChaoticMonoid SkewNat)

/-- The chaotic bicategory with the first projection as tensor product of 1-cells. -/
def monoidal : MonoidalBicategory Skew where
  toTensorAssociator := assoc (fun x _ => x) 1
  pentagonator := pentagonator _ _
  associahedron := associahedron _ _
  tensorUnit := unit _ _
  twoUnitors := twoUnitors _ _
  unitPrism₂ := fun _ _ _ => twoCell_eq _ _
  unitPrism₃ := fun _ _ _ => twoCell_eq _ _

/-- The skew sum acting on itself. -/
def module : ModuleTwoCategory monoidal Skew :=
  ModuleTwoCategory.regular monoidal

/-- The pseudofunctor with `φ` on 1-cells. -/
def functor (φ : ℕ → ℕ) : Skew ⥤ᵖ Skew where
  obj X := X
  map f := cell ⟨φ (elt f).as⟩
  map₂ _ := (twoCellIso _ _).hom
  mapId _ := twoCellIso _ _
  mapComp _ _ := twoCellIso _ _
  map₂_id _ := twoCell_eq _ _
  map₂_comp _ _ := twoCell_eq _ _
  map₂_whisker_left _ _ _ _ := twoCell_eq _ _
  map₂_whisker_right _ _ := twoCell_eq _ _
  map₂_associator _ _ _ := twoCell_eq _ _
  map₂_left_unitor _ := twoCell_eq _ _
  map₂_right_unitor _ := twoCell_eq _ _

/-- The module 2-functor with `φ` on 1-cells and every component of `χ` equal to `x`. -/
def endo (φ : ℕ → ℕ) (x : ℕ) : ModuleTwoFunctor module module where
  toPseudofunctor := functor φ
  χ := ChaoticSymmetric.trans _ _ fun _ => cell ⟨x⟩
  χ_isEquivalence := fun _ => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := cell (⟨x⟩ : SkewNat)) (g := cell (⟨x⟩ : SkewNat)) (twoCellIso _ _) (twoCellIso _ _), rfl⟩
  ω _ _ _ := twoCellIso _ _
  ω_naturality _ _ _ := twoCell_eq _ _
  γ _ := twoCellIso _ _
  γ_naturality _ := twoCell_eq _ _
  assoc_axiom _ _ _ _ := twoCell_eq _ _
  unit_axiom _ _ := twoCell_eq _ _

/-- The module transformation with component `y`. -/
def trans {φ φ' : ℕ → ℕ} {x x' : ℕ} (y : ℕ) :
    ModuleTwoFunctor.Transformation (endo φ x) (endo φ' x') where
  trans := ChaoticSymmetric.trans _ _ fun _ => cell ⟨y⟩
  comparison _ _ := twoCellIso _ _
  comparison_naturality _ _ := twoCell_eq _ _
  assoc_axiom _ _ _ := twoCell_eq _ _
  unit_axiom _ := twoCell_eq _ _

/-- The element of a 1-cell. -/
def num {X Y : Skew} (f : X ⟶ Y) : ℕ := (elt f).as

/-- The identity is `0`. -/
theorem num_id (X : Skew) : num (𝟙 X) = 0 := rfl

/-- A composite is the skew sum. -/
theorem num_comp {X Y Z : Skew} (f : X ⟶ Y) (g : Y ⟶ Z) :
    num (f ≫ g) = 2 * num f + num g + 1 := rfl

/-- The component of `χ` of `endo φ x` is `x`. -/
theorem num_endo_χ (φ : ℕ → ℕ) (x : ℕ) (c m : Skew) :
    num ((endo φ x).χApp c m) = x := rfl

/-- The component of `trans y` is `y`. -/
theorem num_trans {φ φ' : ℕ → ℕ} {x x' : ℕ} (y : ℕ) (m : Skew) :
    num ((trans (φ := φ) (φ' := φ') (x := x) (x' := x') y).trans.app m) = y := rfl

end HigherFusion.ChaoticEndo
