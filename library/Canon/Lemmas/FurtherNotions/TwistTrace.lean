import Canon.Lemmas.Checks.SphericalDimension
import Canon.Lemmas.FurtherTheory.RelativeModular.RibbonTraces
import Canon.Lemmas.StringNet.LoopUnit
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Twists as partial traces

The twist of an object of a ribbon category is the partial trace of its braiding with itself. This
partial trace makes sense for the objects of the centre of a pivotal category. It is the identity
for the unit object.

## Main results

* `FurtherNotions.rightPartialTrace_braiding`, `FurtherNotions.partialTracePlus_braiding`: the twist.
* `FurtherNotions.partialTracePlus_braiding_unit`: the unit object.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace FurtherNotions

universe v u

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- In a ribbon category the twist of an object is the partial trace of its braiding with itself. -/
theorem rightPartialTrace_braiding (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    ModifiedTrace.rightPartialTrace θ X (β_ X X).hom = θ.hom.app X := by
  unfold ModifiedTrace.rightPartialTrace ModifiedTrace.twistedEvaluation
  generalize θ.hom.app X = t
  change X ⟶ X at t
  have h1 : (β_ X X).hom ▷ Xᘁ ≫ (α_ X X Xᘁ).hom ≫ X ◁ t ▷ Xᘁ =
      t ▷ X ▷ Xᘁ ≫ (β_ X X).hom ▷ Xᘁ ≫ (α_ X X Xᘁ).hom := by
    rw [← associator_naturality_middle, ← comp_whiskerRight_assoc,
      ← BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc]
  have h2 := BraidedCategory.hexagon_forward X X Xᘁ
  have h3 : X ◁ η_ X Xᘁ ≫ (α_ X X Xᘁ).inv ≫ t ▷ X ▷ Xᘁ ≫ (α_ X X Xᘁ).hom =
      t ▷ 𝟙_ C ≫ X ◁ η_ X Xᘁ := by
    rw [associator_naturality_left, Iso.inv_hom_id_assoc, ← whisker_exchange]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  erw [reassoc_of% h1, ← reassoc_of% h2, reassoc_of% h3]
  rw [BraidedCategory.braiding_naturality_right_assoc,
    ExactPairing.evaluation_coevaluation_assoc]
  simp

/-- For the pivotal structure of a ribbon structure the partial trace of the braiding of an object
with itself is its twist. -/
theorem partialTracePlus_braiding {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (X : C) :
    letI := twistPivotal θ hθ.1
    partialTracePlus PivotalCategoryB.pivotalNatIso (β_ X X).hom = θ.hom.app X := by
  let _ := twistPivotal θ hθ.1
  rw [PivotalCategoryB.partialTracePlus_eq_ptrRight, ModifiedTrace.ptrRight_twistPivotal hθ,
    rightPartialTrace_braiding]

end Twist

section Unit

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- The partial trace of an identity, when the object that is closed has the right dimension `1`. -/
theorem partialTracePlus_id {X Y : C} (h : PivotalCategoryB.rightTrace (𝟙 Y) = 𝟙 (𝟙_ C)) :
    partialTracePlus PivotalCategoryB.pivotalNatIso (𝟙 (X ⊗ Y)) = 𝟙 X := by
  have h1 : X ◁ η_ Y (Yᘁ : C) ≫ X ◁ (PivotalCategoryB.pivotalIso Y).hom ▷ (Yᘁ : C) ≫
      X ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) = 𝟙 (X ⊗ 𝟙_ C) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_id, ← h, PivotalCategoryB.rightTrace, Category.id_comp]
  rw [partialTracePlus, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]
  change (ρ_ X).inv ≫ X ◁ η_ Y (Yᘁ : C) ≫ X ◁ (PivotalCategoryB.pivotalIso Y).hom ▷ (Yᘁ : C) ≫
    X ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (ρ_ X).hom = 𝟙 X
  rw [reassoc_of% h1, Iso.inv_hom_id]

/-- The unit object has the right dimension `1`. -/
theorem rightTrace_id_unit : PivotalCategoryB.rightTrace (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := by
  let e := StringNet.unitDualIso C
  rw [← Checks.dim_rightDual_eq_rightTrace_id, ← PivotalCategoryB.dim_unit]
  dsimp only [PivotalCategoryB.dim]
  rw [← e.inv_hom_id, PivotalCategoryB.leftTrace_comp_comm, e.hom_inv_id]

/-- In the centre the partial trace of the braiding of the unit object with itself is the
identity. -/
theorem partialTracePlus_braiding_unit (C : Type*) [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] :
    partialTracePlus PivotalCategoryB.pivotalNatIso
      (β_ (𝟙_ (Center C)) (𝟙_ (Center C))).hom.f = 𝟙 (𝟙_ C) := by
  rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  exact partialTracePlus_id rightTrace_id_unit

end Unit

end FurtherNotions
