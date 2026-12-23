import Canon.Lemmas.CategoryTheory.ElementsDescent
import Canon.Lemmas.FurtherTheory.RotationPictures

/-!
# All pictures come from the framed ones by turning the frames

A cell has, besides the standard frame of `ℝ³`, the frames that arise from it by rotations, in
families over its parameters.  A picture pulls the frames of its target back to frames of its
source, between which it is a map of framed regions.  So the cells with turned frames are the
elements of a presheaf on the category of pictures.  Since a turned frame is isomorphic to the
standard one, they are equivalent to the cells with the standard frame, the framed pictures.  The
rotations act on the cells with turned frames, simply transitively on the frames of each cell, and
the category of all pictures is the quotient by this action.

## Main definitions

* `HigherFusion.turnedFrames`: the turned frames of the cells.
* `HigherFusion.framedToTurned`: the cells with the standard frame among those with turned frames.
* `HigherFusion.turnFrames`: the action of the rotations.
* `HigherFusion.turnedToPicture`: the functor that forgets the frame.

## Main results

* `HigherFusion.isEquivalence_framedToTurned_and_existsUnique`: the category of pictures is the
  quotient by the rotations of a category that is equivalent to the framed pictures.
-/

universe v u

open CategoryTheory HigherBord Opposite

noncomputable section

namespace HigherFusion

/-- The rotations over the parameters of the source of a picture that rotations over those of its
target give. -/
def Picture.pullRot {J K : Cell} (f : Picture J K)
    (γ : C(ExtSimplex K.dim, Matrix.rotationGroup 3)) :
    C(ExtSimplex J.dim, Matrix.rotationGroup 3) :=
  γ.comp ⟨_, ExtSimplex.continuous_map f.tube.param⟩

/-- The frames of the cells that arise from the standard one by rotations, in families over the
parameters, as a presheaf on the category of pictures: a picture pulls the frame `b` of its target
back to `f.pullRot b * f.rot`. -/
def turnedFrames : PictureCellᵒᵖ ⥤ Type where
  obj J := C(ExtSimplex J.unop.cell.dim, Matrix.rotationGroup 3)
  map f := ↾fun b => f.unop.pullRot b * f.unop.rot
  map_id J := ConcreteCategory.hom_ext _ _ fun b => ContinuousMap.ext fun s => by
    change b (ExtSimplex.map OrderHom.id s) * 1 = b s
    rw [OrderHom.id_coe, ExtSimplex.map_id, mul_one]
  map_comp f g := ConcreteCategory.hom_ext _ _ fun b => ContinuousMap.ext fun s => by
    change b (ExtSimplex.map (f.unop.tube.param.comp g.unop.tube.param) s) *
        (f.unop.rot (ExtSimplex.map g.unop.tube.param s) * g.unop.rot s) =
      b (ExtSimplex.map f.unop.tube.param (ExtSimplex.map g.unop.tube.param s)) *
        f.unop.rot (ExtSimplex.map g.unop.tube.param s) * g.unop.rot s
    rw [OrderHom.comp_coe, ExtSimplex.map_comp, mul_assoc]

/-- A cell with a turned frame. -/
abbrev turnedCell (J : PictureCell) (a : C(ExtSimplex J.cell.dim, Matrix.rotationGroup 3)) :
    turnedFrames.Elementsᵒᵖ :=
  op (turnedFrames.elementsMk (op J) a)

variable {J K : PictureCell} {a : C(ExtSimplex J.cell.dim, Matrix.rotationGroup 3)}
  {b : C(ExtSimplex K.cell.dim, Matrix.rotationGroup 3)}

/-- A picture as a map between cells with frames that correspond to each other. -/
abbrev turnedHom (f : J ⟶ K) (h : f.pullRot b * f.rot = a) : turnedCell J a ⟶ turnedCell K b :=
  Quiver.Hom.op ⟨f.op, h⟩

/-- The action of the rotations on the cells with turned frames: they turn the frames of the source
and the target of a map and leave its picture. -/
abbrev turnFrames (f : J ⟶ K) (h : f.pullRot b * f.rot = a)
    (γ : C(ExtSimplex K.cell.dim, Matrix.rotationGroup 3)) :
    turnedCell J (f.pullRot γ * a) ⟶ turnedCell K (γ * b) :=
  turnedHom f (by rw [← h, ← mul_assoc]; rfl)

/-- The functor that forgets the frames. -/
abbrev turnedToPicture : turnedFrames.Elementsᵒᵖ ⥤ PictureCell :=
  (CategoryOfElements.π turnedFrames).leftOp

/-- The cells with the standard frame among the cells with turned frames. -/
def framedToTurned : FramedPictureCell ⥤ turnedFrames.Elementsᵒᵖ where
  obj J := turnedCell (FramedPictureCell.incl.obj J) 1
  map f := turnedHom (FramedPictureCell.incl.map f) ((one_mul f.1.rot).trans f.2)

/-- **All pictures come from the framed ones by turning the frames.**  The framed pictures are
equivalent to the cells with turned frames, and the category of pictures is the quotient of these by
the rotations: a functor on the cells with turned frames that does not change when the frames are
turned is a functor on the category of pictures, in exactly one way. -/
theorem isEquivalence_framedToTurned_and_existsUnique :
    framedToTurned.IsEquivalence ∧ framedToTurned ⋙ turnedToPicture = FramedPictureCell.incl ∧
      ∀ (E : Type u) [Category.{v} E] (Φ : turnedFrames.Elementsᵒᵖ ⥤ E),
        (∀ {J K : PictureCell} {a b} (f : J ⟶ K) (h : f.pullRot b * f.rot = a) (γ),
          Arrow.mk (Φ.map (turnFrames f h γ)) = Arrow.mk (Φ.map (turnedHom f h))) →
        ∃! Ψ : PictureCell ⥤ E, turnedToPicture ⋙ Ψ = Φ := by
  refine ⟨{
    faithful := ⟨fun h => Subtype.ext congr($(h).unop.1.unop)⟩
    full := ⟨fun g => ⟨⟨g.unop.1.unop, (one_mul g.unop.1.unop.rot).symm.trans g.unop.2⟩, rfl⟩⟩
    essSurj := ⟨?_⟩ }, rfl, fun E _ Φ hΦ => ?_⟩
  · rintro ⟨⟨J, a⟩⟩
    obtain ⟨r, -, hr⟩ := Ribbon.exists_rotationIso J.unop a
    exact ⟨J.unop, ⟨(CategoryOfElements.isoMk _ _ r.op ((one_mul r.hom.rot).trans hr)).symm.op⟩⟩
  have : ∀ J, Nonempty (turnedFrames.obj J) := fun J =>
    ⟨(1 : C(ExtSimplex J.unop.cell.dim, Matrix.rotationGroup 3))⟩
  obtain ⟨Ψ, hΨ, h⟩ := CategoryOfElements.existsUnique_π_comp Φ.rightOp fun {K J} f
      (b b' : C(ExtSimplex K.unop.cell.dim, Matrix.rotationGroup 3)) => by
    have e : ∀ {a c} (h : f.unop.pullRot c * f.unop.rot = a), c = b →
        Arrow.mk (turnedHom f.unop h) = Arrow.mk (turnedHom f.unop (b := b) rfl) := by
      rintro _ _ rfl rfl
      rfl
    have h := (congrArg Φ.mapArrow.obj (e _ (inv_mul_cancel_right b b'))).symm.trans
      (hΦ f.unop (b := b') rfl (b * b'⁻¹))
    exact congrArg (fun a : Arrow E => Arrow.mk a.hom.op) h
  exact ⟨Ψ.unop, congrArg Functor.leftOp hΨ, fun Ψ' h' =>
    congrArg Functor.unop (h Ψ'.op (congrArg Functor.rightOp h'))⟩

end HigherFusion

end
