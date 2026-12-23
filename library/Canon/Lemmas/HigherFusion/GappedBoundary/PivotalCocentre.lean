import Canon.Lemmas.TensorCat.DoubleDualChange
import Canon.Lemmas.TensorCat.TwistedHalfBraiding
import Canon.TensorCat.DrinfeldCenter
import Canon.TensorCat.DrinfeldCocenter
import Canon.TensorCat.Pivotal

/-!
# The cocentre of a pivotal category and its centre

Composing each half-braiding with the pivotal isomorphism of the variable identifies the
Drinfeld centre of a pivotal category with its category of objects with a twisted half-braiding.

* `HigherFusion.pivotalCocentre`: this functor.
* `HigherFusion.pivotalCocentre_isEquivalence`: it is an equivalence.
-/

noncomputable section

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The tensor clause of a twisted half-braiding, for a half-braiding composed with the pivotal
isomorphism. -/
private theorem pivotal_twisted_tensor {X : C} (σ : HalfBraiding X) (Y Z : C) :
    (σ.β (Y ⊗ Z)).hom ≫ (pivotalIso (Y ⊗ Z)).hom ▷ X =
      (α_ X Y Z).inv ≫ ((σ.β Y).hom ≫ (pivotalIso Y).hom ▷ X) ▷ Z ≫
        (α_ ((Yᘁ : C)ᘁ : C) X Z).hom ≫
        ((Yᘁ : C)ᘁ : C) ◁ ((σ.β Z).hom ≫ (pivotalIso Z).hom ▷ X) ≫
        (α_ ((Yᘁ : C)ᘁ : C) ((Zᘁ : C)ᘁ : C) X).inv ≫ inv (doubleDualTensorHom Y Z) ▷ X := by
  have e : (pivotalIso (Y ⊗ Z)).hom = ((pivotalIso Y).hom ▷ Z ≫
      ((Yᘁ : C)ᘁ : C) ◁ (pivotalIso Z).hom) ≫ inv (doubleDualTensorHom Y Z) := by
    rw [IsIso.eq_comp_inv, ← MonoidalCategory.tensorHom_def, ← pivotalIso_tensor]
  rw [e, σ.monoidal]
  simp only [comp_whiskerRight, whisker_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
    associator_naturality_left_assoc]

/-- A half-braiding composed with the pivotal isomorphism is natural against double duals. -/
private theorem pivotal_twisted_naturality {X : C} (σ : HalfBraiding X) {Y Z : C} (f : Y ⟶ Z) :
    X ◁ f ≫ (σ.β Z).hom ≫ (pivotalIso Z).hom ▷ X =
      ((σ.β Y).hom ≫ (pivotalIso Y).hom ▷ X) ≫ (fᘁ)ᘁ ▷ X := by
  rw [σ.naturality_assoc, Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    pivotalIso_naturality]

/-- The twisted half-braiding of a half-braiding in a pivotal category. -/
private def pivotalTwist {X : C} (σ : HalfBraiding X) : DrinfeldCocenter.TwistedHalfBraiding X :=
  ⟨fun Y => σ.β Y ≪≫ whiskerRightIso (pivotalIso Y) X,
    fun _ _ f => pivotal_twisted_naturality σ f,
    twisted_unit_of_tensor (fun Y => σ.β Y ≪≫ whiskerRightIso (pivotalIso Y) X)
      (fun f => pivotal_twisted_naturality σ f) (pivotal_twisted_tensor σ),
    pivotal_twisted_tensor σ⟩

/-- The half-braiding of a twisted half-braiding in a pivotal category. -/
private def pivotalUntwist {X : C} (γ : DrinfeldCocenter.TwistedHalfBraiding X) :
    HalfBraiding X where
  β Y := γ.1 Y ≪≫ whiskerRightIso (pivotalIso Y).symm X
  naturality {Y Z} f := by
    have h : (fᘁ)ᘁ ≫ (pivotalIso Z).inv = (pivotalIso Y).inv ≫ f := by
      rw [Iso.comp_inv_eq, Category.assoc, pivotalIso_naturality, Iso.inv_hom_id_assoc]
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
    rw [← comp_whiskerRight, ← h, comp_whiskerRight, ← Category.assoc, γ.2.1 f, Category.assoc]
  monoidal Y Z := by
    have e : (pivotalIso (Y ⊗ Z)).inv = doubleDualTensorHom Y Z ≫
        ((pivotalIso Y).inv ⊗ₘ (pivotalIso Z).inv) := by
      rw [← cancel_epi (pivotalIso (Y ⊗ Z)).hom, Iso.hom_inv_id, ← Category.assoc,
        pivotalIso_tensor, tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
        id_tensorHom_id]
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [γ.2.2.2 Y Z, e]
    simp only [Category.assoc, comp_whiskerRight, inv_hom_whiskerRight'_assoc]
    rw [MonoidalCategory.tensorHom_def]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, whisker_assoc,
      Category.assoc]
    rw [← associator_inv_naturality_left_assoc, Iso.inv_hom_id_assoc, whisker_exchange_assoc,
      associator_naturality_left_assoc]

/-- A morphism commutes with two families of half-braidings exactly when it commutes with their
composites with the pivotal isomorphism. -/
private theorem comm_pivotal_iff {X Y U : C} (a : X ⊗ U ⟶ U ⊗ X) (b : Y ⊗ U ⟶ U ⊗ Y)
    (g : X ⟶ Y) :
    g ▷ U ≫ b ≫ (pivotalIso U).hom ▷ Y =
        (a ≫ (pivotalIso U).hom ▷ X) ≫ ((Uᘁ : C)ᘁ : C) ◁ g ↔
      g ▷ U ≫ b = a ≫ U ◁ g := by
  rw [Category.assoc, ← whisker_exchange, ← Category.assoc, ← Category.assoc, cancel_mono]

variable (C) in
/-- In a pivotal category, the functor from the Drinfeld centre to the category of objects with a
twisted half-braiding that composes each half-braiding with the pivotal isomorphism. -/
def pivotalCocentre : DrinfeldCenter C ⥤ DrinfeldCocenter.ofRigid C where
  obj X := DrinfeldCocenter.mk ((DrinfeldCenter.forget C).obj X)
    (pivotalTwist (show Center C from X).2)
  map {X Y} f := ⟨(DrinfeldCenter.forget C).map f, fun U =>
    (comm_pivotal_iff (DrinfeldCenter.halfBraiding X U).hom (DrinfeldCenter.halfBraiding Y U).hom
      ((DrinfeldCenter.forget C).map f)).mpr (DrinfeldCenter.halfBraiding_comm f U)⟩

/-- The underlying morphism is unchanged. -/
theorem forget_map_pivotalCocentre {X Y : DrinfeldCenter C} (f : X ⟶ Y) :
    (DrinfeldCocenter.forget C).map ((pivotalCocentre C).map f) =
      (DrinfeldCenter.forget C).map f :=
  rfl

/-- The twisted half-braiding of the image. -/
theorem halfBraiding_pivotalCocentre (X : DrinfeldCenter C) (U : C) :
    (DrinfeldCocenter.halfBraiding ((pivotalCocentre C).obj X) U).hom =
      (DrinfeldCenter.halfBraiding X U).hom ≫
        (pivotalIso U).hom ▷ (DrinfeldCenter.forget C).obj X :=
  rfl

/-- In a pivotal category the centre is equivalent to the category of objects with a twisted
half-braiding. -/
theorem pivotalCocentre_isEquivalence : (pivotalCocentre C).IsEquivalence where
  faithful := ⟨fun h => DrinfeldCenter.hom_ext (congrArg Subtype.val h)⟩
  full := ⟨fun {X Y} g => ⟨DrinfeldCenter.homMk g.1 (fun U =>
    (comm_pivotal_iff (DrinfeldCenter.halfBraiding X U).hom (DrinfeldCenter.halfBraiding Y U).hom
      g.1).mp (g.2 U)), rfl⟩⟩
  essSurj := ⟨fun P => by
    let Q : (X : C) × DrinfeldCocenter.TwistedHalfBraiding X := P
    refine ⟨DrinfeldCenter.mk Q.1 (pivotalUntwist Q.2), ⟨eqToIso ?_⟩⟩
    change DrinfeldCocenter.mk Q.1 (pivotalTwist (pivotalUntwist Q.2)) =
      DrinfeldCocenter.mk Q.1 Q.2
    congr 1
    refine Subtype.ext (funext fun Y => Iso.ext ?_)
    change ((Q.2.1 Y).hom ≫ (pivotalIso Y).inv ▷ Q.1) ≫ (pivotalIso Y).hom ▷ Q.1 = _
    simp⟩

end HigherFusion

end
