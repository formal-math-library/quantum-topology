/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# Full subcategories that are monoidal up to isomorphism

A full subcategory of a monoidal category is monoidal if the unit and the tensor products of its
objects are isomorphic to objects of it.

## Main results

* `FurtherNotions.exists_monoidalCategory_fullSubcategory`
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions

/-- If the unit and the tensor products of the objects with a property are isomorphic to objects
with it, then their full subcategory has a monoidal structure with a monoidal inclusion. -/
theorem exists_monoidalCategory_fullSubcategory {C : Type*} [Category* C] [MonoidalCategory C]
    (P : ObjectProperty C) (hunit : P.isoClosure (𝟙_ C))
    (htensor : ∀ X Y, P X → P Y → P.isoClosure (X ⊗ Y)) :
    ∃ _ : MonoidalCategory P.FullSubcategory, Nonempty P.ι.Monoidal := by
  have : P.isoClosure.IsMonoidal :=
    { prop_unit := hunit
      prop_tensor := fun _ _ ⟨X, hX, ⟨e⟩⟩ ⟨Y, hY, ⟨f⟩⟩ =>
        P.isoClosure.prop_of_iso (e ⊗ᵢ f).symm (htensor X Y hX hY) }
  let e := (ObjectProperty.ιOfLE P.le_isoClosure).asEquivalence.symm
  let F := (Monoidal.equivalenceTransported e).inverse
  exact ⟨Monoidal.transport e, ⟨(inferInstance : (F ⋙ P.isoClosure.ι).Monoidal)⟩⟩

end FurtherNotions
