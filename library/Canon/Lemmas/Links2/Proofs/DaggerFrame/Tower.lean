/-
The frames of an object of a unitary fusion category in the limit category of a tower.
-/
import Canon.Lemmas.TensorCat.FusionTower.Frame
import Canon.Published2.DaggerFrame

/-!
# Frames in the limit category of a tower

The proofs use frames of an object of a unitary fusion category, in the limit category of the tower
of another object.  They are the official frames, in this dagger category, over the unit object.

## Main statement

* `Published2.Links.DaggerFrame.isFrame_iff`
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.DaggerFrame

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsUnitaryFusion C] {A c : C}

/-- **The frames agree**: a finite family of morphisms from the unit object to `c` in the limit
category of the tower of `A` is an official frame if and only if it is a frame of the proofs, with
any names for its members. -/
theorem isFrame_iff {ι : Type} [Fintype ι] (f : ι → ((⟨𝟙_ C⟩ : TowerLimit A) ⟶ ⟨c⟩)) :
    Published2.DaggerFrame.IsFrame f ↔
      ∃ (F : TowerFrame A c) (e : ι ≃ F.J), ∀ i, F.f (e i) = f i := by
  classical
  refine ⟨fun h => ⟨⟨ι, f, h⟩, .refl ι, fun _ => rfl⟩, ?_⟩
  rintro ⟨F, e, h⟩
  obtain rfl : F.f ∘ e = f := funext h
  exact (Equiv.sum_comp e _).trans F.sum_dagger_comp

end Published2.Links.DaggerFrame
