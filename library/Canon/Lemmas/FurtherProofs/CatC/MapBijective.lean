/-
Functors that are bijective on the maps between two objects.
-/
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.NatIso

/-!
# Functors that are bijective on the maps between two objects

## Main results

* `FurtherProofs.map_bijective_of_iso`: this is invariant under isomorphisms.
* `FurtherProofs.isIso_of_map_bijective`: such functors reflect isomorphisms.
-/

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace FurtherProofs

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Bijectivity of a functor on the maps between two objects is invariant under isomorphisms of the
functor and of the objects. -/
theorem map_bijective_of_iso {R R' : C ⥤ D} (e : R ≅ R') {x y x' y' : C} (i : x ≅ x') (j : y ≅ y')
    (h : Function.Bijective (R.map : (x ⟶ y) → _)) :
    Function.Bijective (R'.map : (x' ⟶ y') → _) := by
  have : R'.map = (R.mapIso i ≪≫ e.app x').homCongr (R.mapIso j ≪≫ e.app y') ∘ R.map ∘
      (i.homCongr j).symm := by
    ext f
    simp
  rw [this]
  exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

/-- A functor that is bijective on the maps between two objects reflects isomorphisms between
them. -/
theorem isIso_of_map_bijective {R : C ⥤ D} {x y : C} {f : x ⟶ y} (hf : IsIso (R.map f))
    (h : Function.Surjective (R.map : (y ⟶ x) → _)) (hx : Function.Injective (R.map : (x ⟶ x) → _))
    (hy : Function.Injective (R.map : (y ⟶ y) → _)) : IsIso f := by
  obtain ⟨g, hg⟩ := h (inv (R.map f))
  exact ⟨g, hx (by simp [hg]), hy (by simp [hg])⟩

end FurtherProofs
