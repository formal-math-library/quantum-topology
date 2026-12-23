/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.Higher.FieldTheory
import Canon.Lemmas.FurtherTheory.BordismLooping.InducedStructureUnique

/-!
# Composites have exactly one induced structure

A symmetric monoidal functor followed by the functor that a map of symmetric monoidal Segal spaces
gives on homotopy categories has exactly one symmetric monoidal structure that the map induces.

## Main results

* `HigherBord.existsUnique_isInducedStructure`
-/

universe u v w

open CategoryTheory HigherCat

namespace HigherBord

/-- A symmetric monoidal functor `F` followed by the functor on homotopy categories of a map `f` of
symmetric monoidal Segal spaces has exactly one symmetric monoidal structure that `f` induces. -/
theorem existsUnique_isInducedStructure {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (B.obj (1 : ℕ)))] [SymmetricCategory (hoCat (B.obj (1 : ℕ)))]
    (cA : InducedComparisons A) (cB : InducedComparisons B) (f : A ⟶ B) {C : Type v}
    [Category.{w} C] [MonoidalCategory C] [BraidedCategory C] (F : C ⥤ hoCat (A.obj (1 : ℕ)))
    [F.Braided] :
    ∃! s : (F ⋙ hoCat.map (f.app (1 : ℕ))).Braided, IsInducedStructure cA cB f F s := by
  obtain ⟨b, hb, hu⟩ := FurtherTheory.existsUnique_isInducedMonoidal cA cB f
  refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
  rintro s ⟨b', hb', rfl⟩
  rw [hu b' hb']

end HigherBord
