/-
Double half-braidings at a fixed half-braided object.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.ComponentExtension
import Canon.Lemmas.TopologicalTheories.Fusion.CentreBicategory

/-!
# Double half-braidings

Let `W` be a half-braided object. The half-braidings of the half-braided objects `X` at `W` and of
`W` at `X` are transformations in `X`. So a trivialisation of the double half-braiding of `X` with
`W` gives one for a retract of `X`, if it commutes with the endomorphism of the retraction.

* `FurtherProofs.EmergentFermions.braidingAt`, `FurtherProofs.EmergentFermions.braidingBack`
* `FurtherProofs.EmergentFermions.doubleSquare`
* `FurtherProofs.EmergentFermions.exists_trivialisation_of_point`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M}

variable (C) in
/-- The half-braidings at an object `z`, as a transformation in the half-braided object. -/
def braidingAt (z : M) :
    (HalfBraided.forget C).comp (tensorRightBy C.toTensorAssociator z) ⟶
      (HalfBraided.forget C).comp (tensorLeftBy C.toTensorAssociator z) where
  app X := X.braiding.app z
  naturality f := TwoHalfBraiding.Hom.cell f z
  naturality_naturality η := by
    exact η.2 z
  naturality_id X := by
    have h₁ : (((HalfBraided.forget C).comp (tensorRightBy C.toTensorAssociator z)).mapId X).hom =
        (C.tensorIdIso X.obj z).hom := by
      refine (congrArg (· ≫ _) ((tensorRightBy C.toTensorAssociator z).map₂_id _)).trans ?_
      refine (Category.id_comp _).trans ?_
      refine (congrArg (· ≫ _) (C.tensor.map₂_id _)).trans ?_
      exact Category.id_comp _
    have h₂ : (((HalfBraided.forget C).comp (tensorLeftBy C.toTensorAssociator z)).mapId X).hom =
        (C.tensorIdIso z X.obj).hom := by
      refine (congrArg (· ≫ _) ((tensorLeftBy C.toTensorAssociator z).map₂_id _)).trans ?_
      refine (Category.id_comp _).trans ?_
      refine (congrArg (· ≫ _) (C.tensor.map₂_id _)).trans ?_
      exact Category.id_comp _
    rw [h₁, h₂]
    change (idCell X.braiding.app z).hom ≫ X.braiding.app z ◁ (C.tensorIdIso z X.obj).hom =
      (C.tensorIdIso X.obj z).hom ▷ X.braiding.app z ≫ (λ_ (X.braiding.app z)).hom ≫
        (ρ_ (X.braiding.app z)).inv
    simp [idCell]
  naturality_comp {X Y W} f g := by
    have h₁ : (((HalfBraided.forget C).comp (tensorRightBy C.toTensorAssociator z)).mapComp f
        g).hom = (rightComp (TwoHalfBraiding.Hom.hom f) (TwoHalfBraiding.Hom.hom g) z).hom := by
      refine (congrArg (· ≫ _) ((tensorRightBy C.toTensorAssociator z).map₂_id _)).trans ?_
      exact Category.id_comp _
    have h₂ : (((HalfBraided.forget C).comp (tensorLeftBy C.toTensorAssociator z)).mapComp f
        g).hom = (leftComp z (TwoHalfBraiding.Hom.hom f) (TwoHalfBraiding.Hom.hom g)).hom := by
      refine (congrArg (· ≫ _) ((tensorLeftBy C.toTensorAssociator z).map₂_id _)).trans ?_
      exact Category.id_comp _
    rw [h₁, h₂]
    change (compCell (TwoHalfBraiding.Hom.cell f) (TwoHalfBraiding.Hom.cell g) z).hom ≫
        X.braiding.app z ◁ (leftComp z _ _).hom =
      (rightComp _ _ z).hom ▷ W.braiding.app z ≫ (α_ _ _ _).hom ≫
        C.tensorHom (TwoHalfBraiding.Hom.hom f) (𝟙 z) ◁ (TwoHalfBraiding.Hom.cell g z).hom ≫
          (α_ _ _ _).inv ≫ (TwoHalfBraiding.Hom.cell f z).hom ▷
            C.tensorHom (𝟙 z) (TwoHalfBraiding.Hom.hom g) ≫ (α_ _ _ _).hom
    simp [compCell]

/-- The half-braiding of `W` at the objects below half-braided objects. -/
def braidingBack (W : HalfBraided C) :
    (HalfBraided.forget C).comp (tensorLeftBy C.toTensorAssociator W.obj) ⟶
      (HalfBraided.forget C).comp (tensorRightBy C.toTensorAssociator W.obj) where
  app X := W.braiding.app X.obj
  naturality f := W.braiding.squares (TwoHalfBraiding.Hom.hom f)
  naturality_naturality η := W.braiding.braid.naturality_naturality η.1
  naturality_id X := by
    have h₁ : (((HalfBraided.forget C).comp (tensorRightBy C.toTensorAssociator W.obj)).mapId
        X).hom = ((tensorRightBy C.toTensorAssociator W.obj).mapId X.obj).hom :=
      (congrArg (· ≫ _) ((tensorRightBy C.toTensorAssociator W.obj).map₂_id _)).trans
        (Category.id_comp _)
    have h₂ : (((HalfBraided.forget C).comp (tensorLeftBy C.toTensorAssociator W.obj)).mapId
        X).hom = ((tensorLeftBy C.toTensorAssociator W.obj).mapId X.obj).hom :=
      (congrArg (· ≫ _) ((tensorLeftBy C.toTensorAssociator W.obj).map₂_id _)).trans
        (Category.id_comp _)
    rw [h₁, h₂]
    exact W.braiding.braid.naturality_id X.obj
  naturality_comp {X Y V} f g := by
    have h₁ : (((HalfBraided.forget C).comp (tensorRightBy C.toTensorAssociator W.obj)).mapComp f
        g).hom = ((tensorRightBy C.toTensorAssociator W.obj).mapComp (TwoHalfBraiding.Hom.hom f)
          (TwoHalfBraiding.Hom.hom g)).hom :=
      (congrArg (· ≫ _) ((tensorRightBy C.toTensorAssociator W.obj).map₂_id _)).trans
        (Category.id_comp _)
    have h₂ : (((HalfBraided.forget C).comp (tensorLeftBy C.toTensorAssociator W.obj)).mapComp f
        g).hom = ((tensorLeftBy C.toTensorAssociator W.obj).mapComp (TwoHalfBraiding.Hom.hom f)
          (TwoHalfBraiding.Hom.hom g)).hom :=
      (congrArg (· ≫ _) ((tensorLeftBy C.toTensorAssociator W.obj).map₂_id _)).trans
        (Category.id_comp _)
    rw [h₁, h₂]
    exact W.braiding.braid.naturality_comp (TwoHalfBraiding.Hom.hom f) (TwoHalfBraiding.Hom.hom g)

/-- The square of the double half-braiding with `W` at a 1-morphism of half-braided objects. -/
def doubleSquare {X Y : HalfBraided C} (f : X ⟶ Y) (W : HalfBraided C) :
    C.tensorHom (TwoHalfBraiding.Hom.hom f) (𝟙 W.obj) ≫ Y.braiding.app W.obj ≫
        W.braiding.app Y.obj ≅
      (X.braiding.app W.obj ≫ W.braiding.app X.obj) ≫
        C.tensorHom (TwoHalfBraiding.Hom.hom f) (𝟙 W.obj) :=
  pasteNat (TwoHalfBraiding.Hom.cell f W.obj) (W.braiding.squares (TwoHalfBraiding.Hom.hom f))

/-- A trivialisation of the double half-braiding of `X` with `W` that commutes with the endomorphism
of a retraction gives one for the retract. -/
theorem exists_trivialisation_of_point {X Y : HalfBraided C} (r : PointRetraction X Y)
    {W : HalfBraided C} {t : X.braiding.app W.obj ≫ W.braiding.app X.obj ≅ 𝟙 _}
    (ht : SquareComm (doubleSquare (r.point ≫ r.back) W) (idNat _) t.hom t.hom) :
    ∃ u : Y.braiding.app W.obj ≫ W.braiding.app Y.obj ≅ 𝟙 _,
      SquareComm (doubleSquare r.point W) (idNat _) t.hom u.hom :=
  Pseudofunctor.StrongTrans.exists_appIso_of_point (θ := braidingAt C W.obj ≫ braidingBack W)
    (θ' := 𝟙 _) r t ht

/-- 2-morphisms out of a retract tensored with an object agree if they agree at the point. -/
theorem ext_point {X Y : HalfBraided C} (r : PointRetraction X Y) {y b : M}
    {f g : C.tensorObj Y.obj y ⟶ b} {η θ : f ⟶ g}
    (h : C.tensorHom (TwoHalfBraiding.Hom.hom r.point) (𝟙 y) ◁ η =
      C.tensorHom (TwoHalfBraiding.Hom.hom r.point) (𝟙 y) ◁ θ) : η = θ :=
  PointTrans.hom_ext_point (F := (HalfBraided.forget C).comp (tensorRightBy C.toTensorAssociator y))
    r h

end FurtherProofs.EmergentFermions
