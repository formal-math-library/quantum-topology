import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Exact sequences in an additive category with a suspension

For a self-equivalence `S` of an additive category, a sequence `X ⟶ Y ⟶ Z ⟶ S X ⟶ S Y` is exact
when the groups of maps into every object, and those of maps out of every object, form exact
sequences at the three middle terms. The exact triangles of a triangulated category give such
sequences, up to signs.

## Main results

* `FurtherNotions.CharacterDual.IsExact`: exact sequences.
* `FurtherNotions.CharacterDual.IsExact.rotate`: an exact sequence can be continued.
-/

universe v u

open CategoryTheory Category Limits

namespace FurtherNotions.CharacterDual

variable {C : Type u} [Category.{v} C] [Preadditive C] (S : C ⥤ C)

/-- The sequence `X ⟶ Y ⟶ Z ⟶ S X ⟶ S Y` is exact at the three middle objects, for the maps into
every object and for the maps out of every object. -/
structure IsExact {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (δ : Z ⟶ S.obj X) : Prop where
  comp₁ : f ≫ g = 0
  comp₂ : g ≫ δ = 0
  comp₃ : δ ≫ S.map f = 0
  out₁ : ∀ {K : C} (u : Y ⟶ K), f ≫ u = 0 → ∃ v, g ≫ v = u
  out₂ : ∀ {K : C} (u : Z ⟶ K), g ≫ u = 0 → ∃ v, δ ≫ v = u
  out₃ : ∀ {K : C} (u : S.obj X ⟶ K), δ ≫ u = 0 → ∃ v, S.map f ≫ v = u
  in₁ : ∀ {K : C} (u : K ⟶ Y), u ≫ g = 0 → ∃ v, v ≫ f = u
  in₂ : ∀ {K : C} (u : K ⟶ Z), u ≫ δ = 0 → ∃ v, v ≫ g = u
  in₃ : ∀ {K : C} (u : K ⟶ S.obj X), u ≫ S.map f = 0 → ∃ v, v ≫ δ = u

variable {S}

section Equivalence

variable [S.IsEquivalence]

/-- An exact sequence can be continued. -/
theorem IsExact.rotate {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ S.obj X}
    (h : IsExact S f g δ) : IsExact S g δ (S.map f) where
  comp₁ := h.comp₂
  comp₂ := h.comp₃
  comp₃ := by
    have : S.PreservesZeroMorphisms := inferInstance
    rw [← S.map_comp, h.comp₁, S.map_zero]
  out₁ := h.out₂
  out₂ := h.out₃
  out₃ {K} u hu := by
    let e := S.objObjPreimageIso K
    obtain ⟨u', hu'⟩ := S.map_surjective (u ≫ e.inv)
    obtain ⟨v, hv⟩ := h.out₁ u' (S.map_injective (by
      rw [S.map_comp, hu', ← assoc, hu, zero_comp, S.map_zero]))
    exact ⟨S.map v ≫ e.hom, by rw [← assoc, ← S.map_comp, hv, hu', assoc, e.inv_hom_id, comp_id]⟩
  in₁ := h.in₂
  in₂ := h.in₃
  in₃ {K} u hu := by
    let e := S.objObjPreimageIso K
    obtain ⟨u', hu'⟩ := S.map_surjective (e.hom ≫ u)
    obtain ⟨v, hv⟩ := h.in₁ u' (S.map_injective (by
      rw [S.map_comp, hu', assoc, hu, comp_zero, S.map_zero]))
    exact ⟨e.inv ≫ S.map v, by rw [assoc, ← S.map_comp, hv, hu', e.inv_hom_id_assoc]⟩

end Equivalence

end FurtherNotions.CharacterDual
