import Canon.HigherFusion.Ribbon.Truncation
import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Grid
import Canon.Lemmas.HigherFusion.Ribbon.SectionRestriction
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Sections on pictures that turn by a twist

On the boxes a diagram of pictures into a cell takes values in the groupoids of grids of a
braided category `E` by pseudosections.  Such a section turns by a natural isomorphism `θ` of the
identity of `E` when, at every picture of the cell of one point, its two isomorphisms at the ends
of the full turn differ by `θ`.  These sections restrict along pictures.

## Main definitions

* `HigherFusion.pictureSet X`, `HigherFusion.framedSet K`: the pictures into a cell, on boxes.
* `HigherFusion.cellGroupoids E`: the grids over the boxes.
* `HigherFusion.TwistedSection θ X`: the sections that turn by `θ`.
* `HigherFusion.TwistedSection.restrict f`: restriction along a picture.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

/-- The pictures into a cell, on boxes. -/
abbrev pictureSet (X : PictureCell) : BoxCellᵒᵖ ⥤ Type :=
  BoxCell.toPicture.op ⋙ corepresented.{0} (op X)

/-- The framed pictures into a cell, on boxes. -/
abbrev framedSet (K : FramedPictureCell) : BoxCellᵒᵖ ⥤ Type :=
  BoxCell.toFramed.op ⋙ corepresented.{0} (op K)

/-- A picture carries the pictures into its source to those into its target. -/
def pictureMap {X Y : PictureCell} (f : X ⟶ Y) : pictureSet X ⟶ pictureSet Y :=
  Functor.whiskerLeft BoxCell.toPicture.op (corepresented.map.{0} f.op)

variable (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]

/-- The groupoids of grids over the boxes. -/
abbrev cellGroupoids : BoxCellᵒᵖ ⥤ Cat.{0, 0} :=
  BoxCell.toIndex.op ⋙ gridDiagram E

/-- The levels are groupoids. -/
instance cellGroupoids.isGroupoid (J : BoxCellᵒᵖ) : IsGroupoid ((cellGroupoids E).obj J) :=
  letI := gridDiagram.groupoid E (BoxCell.toIndex.op.obj J)
  inferInstanceAs (IsGroupoid ((gridDiagram E).obj (BoxCell.toIndex.op.obj J)))

/-- The object of `E` of a grid on the cell of one point. -/
def squareValue : (cellGroupoids E).obj (op (squareBox 0)) ⥤ E :=
  Core.inclusion (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌) ⋙ (CategoryTheory.evaluation _ _).obj 0 ⋙
    (letI := rowMonoidal E ⦋1⦌; Chain.eval (Chain E ⦋1⦌) (Fin.zero_le (1 : Fin 2))) ⋙
      Chain.eval E (Fin.zero_le (1 : Fin 2))

variable {E} (θ : 𝟭 E ≅ 𝟭 E) {X Y Z : PictureCell}

/-- The end of the interval as an arrow of boxes. -/
abbrev turnEnd (v : Fin 2) : (op (squareBox 1) : BoxCellᵒᵖ) ⟶ op (squareBox 0) :=
  (squareVertexOperator v).op

/-- At the picture `y` of the point and a picture `x` over the interval that ends at it, the
section turns by `θ`. -/
def TurnsBy (φ : PseudoSection (pictureSet X) (cellGroupoids E))
    (x : (pictureSet X).obj (op (squareBox 1))) (y : (pictureSet X).obj (op (squareBox 0)))
    (h : ∀ v, (pictureSet X).map (turnEnd v) x = y) : Prop :=
  (squareValue E).map (φ.step (turnEnd 0) (h 0)) ≫
      θ.hom.app ((squareValue E).obj (φ.obj y)) =
    (squareValue E).map (φ.step (turnEnd 1) (h 1))

/-- The full turn before a picture ends at it. -/
theorem map_turnEnd (g : PictureCell.mk (squareCell 0) ⟶ X) (v : Fin 2) :
    (pictureSet X).map (turnEnd v) (ULift.up (fullTurnPicture ≫ g).op) = ULift.up g.op :=
  ULift.ext _ _ (congrArg Quiver.Hom.op ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g) (squareVertex_comp_fullTurnPicture v)).trans (Category.id_comp g))))

/-- A section turns by `θ` at every picture of the cell of one point. -/
def IsTwisted (φ : PseudoSection (pictureSet X) (cellGroupoids E)) : Prop :=
  ∀ g : PictureCell.mk (squareCell 0) ⟶ X,
    TurnsBy θ φ (ULift.up (fullTurnPicture ≫ g).op) (ULift.up g.op) (map_turnEnd g)

/-- Restriction along a picture keeps the twist. -/
theorem IsTwisted.precomp {φ : PseudoSection (pictureSet Y) (cellGroupoids E)}
    (hφ : IsTwisted θ φ) (f : X ⟶ Y) :
    IsTwisted θ ((PseudoSection.precomp (pictureMap f)).obj φ) := by
  intro g
  have h : ∀ x y (h : ∀ v, (pictureSet Y).map (turnEnd v) x = y),
      x = ULift.up (fullTurnPicture ≫ g ≫ f).op → y = ULift.up (g ≫ f).op → TurnsBy θ φ x y h := by
    rintro x y h rfl rfl
    exact hφ (g ≫ f)
  have hv : ∀ v, (pictureSet Y).map (turnEnd v)
      ((pictureMap f).app _ (ULift.up (fullTurnPicture ≫ g).op)) =
        (pictureMap f).app _ (ULift.up g.op) := fun v =>
    (NatTrans.naturality_apply (pictureMap f) (turnEnd v) _).symm.trans
      (congrArg ((pictureMap f).app _) (map_turnEnd g v))
  have := h _ _ hv (ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _)))
    (ULift.ext _ _ rfl)
  unfold TurnsBy at this ⊢
  refine (congrArg (· ≫ θ.hom.app _) (congrArg (squareValue E).map
    (PseudoSection.precomp_step (pictureMap f) φ (turnEnd 0) _ (hv 0)))).trans (this.trans ?_)
  exact congrArg (squareValue E).map
    (PseudoSection.precomp_step (pictureMap f) φ (turnEnd 1) _ (hv 1)).symm

/-- The sections on the pictures into a cell that turn by `θ`. -/
abbrev TwistedSection (X : PictureCell) :=
  ObjectProperty.FullSubcategory fun φ : PseudoSection (pictureSet X) (cellGroupoids E) =>
    IsTwisted θ φ

namespace TwistedSection

/-- The sections of twisted sections. -/
abbrev forget (X : PictureCell) :
    TwistedSection θ X ⥤ PseudoSection (pictureSet X) (cellGroupoids E) :=
  ObjectProperty.ι _

/-- Restriction of twisted sections along a picture. -/
def restrict (f : X ⟶ Y) : TwistedSection θ Y ⥤ TwistedSection θ X :=
  ObjectProperty.lift _ (forget θ Y ⋙ PseudoSection.precomp (pictureMap f))
    fun φ => φ.property.precomp θ f

/-- Twisted sections form a groupoid. -/
instance isGroupoid (X : PictureCell) : IsGroupoid (TwistedSection θ X) where
  all_isIso a :=
    have : IsIso ((forget θ X).map a) := IsGroupoid.all_isIso _
    isIso_of_reflects_iso a (forget θ X)

/-- The value at a picture of a box into the cell. -/
def value {X : PictureCell} {J : BoxCell} (g : BoxCell.toPicture.obj J ⟶ X) :
    TwistedSection θ X ⥤ (cellGroupoids E).obj (op J) :=
  forget θ X ⋙ PseudoSection.eval (P := pictureSet X) (ULift.up g.op)

end TwistedSection

end HigherFusion

end
