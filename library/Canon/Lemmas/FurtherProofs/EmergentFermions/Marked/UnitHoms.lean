/-
Units of the centre are equivalent.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Module.EvaluationUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Below
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EquivalenceOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitBraided

/-!
# Units of the centre are equivalent

The unitors of the tensor product of two units of the centre are 1-morphisms of half-braided
objects, and equivalences.

* `FurtherProofs.EmergentFermions.exists_hom_unitBraided`: two units of the centre are equivalent
  as half-braided objects.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

namespace FurtherProofs.EmergentFermions

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B}

/-- Two units of the centre are equivalent as half-braided objects. -/
theorem exists_hom_unitBraided (L : TensorLaws MB) (U V : CentreUnit MB) :
    ∃ f : unitBraided U ⟶ unitBraided V,
      Bicategory.IsEquivalence (TwoHalfBraiding.Hom.hom f) := by
  let X : HalfBraided MB := ⟨_, L.tensorBraiding U.braiding V.braiding⟩
  let l : X ⟶ unitBraided V := ⟨_, U.left V.braiding, U.left_natural _, U.left_monoidal _⟩
  let r : X ⟶ unitBraided U := ⟨_, V.right U.braiding, V.right_natural _, V.right_monoidal _⟩
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ :=
    isEquivalence_of_below r (Bicategory.isEquivalence_app MB.tensorUnit.rightUnitor _)
  exact ⟨g ≫ l, .comp ⟨_, ⟨(isoVal ε).symm⟩, ⟨(isoVal η).symm⟩⟩
    (Bicategory.isEquivalence_app MB.tensorUnit.leftUnitor _)⟩

end FurtherProofs.EmergentFermions
