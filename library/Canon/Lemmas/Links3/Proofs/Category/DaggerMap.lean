import Canon.Lemmas.Links3.Proofs.Category.UnitaryFusion
import Canon.Other.Proofs.Lemmas.Category.LinearTensor.Dagger

/-!
# The dagger as a conjugate-linear map

The proofs turn the adjoints of a unitary structure into conjugate-linear maps of morphism spaces.
These maps are the official dagger `TensorCat.DaggerCategory`.
-/

universe v u

open CategoryTheory

namespace Published3.Links.DaggerMap

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- **The conjugate-linear maps given by a unitary structure form exactly one official dagger.** -/
theorem existsUnique_dagger_eq (U : Canon.MonoidalUnitaryStructure C) :
    ∃! D : TensorCat.DaggerCategory C,
      ∀ X Y : C, D.dagger = Canon.LinearTensor.daggerMap U X Y := by
  refine ⟨UnitaryFusion.daggerCategory U, fun _ _ => rfl, fun D hD => ?_⟩
  obtain ⟨d, _, _⟩ := D
  obtain rfl : @d = fun {X Y} => Canon.LinearTensor.daggerMap U X Y := by
    ext X Y f
    exact congrArg (· f) (hD X Y)
  rfl

end Published3.Links.DaggerMap
