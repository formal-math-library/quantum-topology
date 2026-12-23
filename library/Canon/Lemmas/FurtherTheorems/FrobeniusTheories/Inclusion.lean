/-
The two presentations of the bicategory of separable symmetric Frobenius algebras are equivalent.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.FurtherTheorems.SeparableFrobenius.Frob

/-!
# Two presentations of the bicategory of separable symmetric Frobenius algebras

`FurtherTheorems.SeparableFrobenius.Frob k` repeats the condition on the 1-morphisms of
`Morita.Frob k`.  The inclusion of the one into the other is an equivalence of bicategories.

## Main results

* `FurtherTheorems.FrobeniusTheories.isBiequivalence_inclusion`
-/

universe u

open CategoryTheory Bicategory Morita

namespace FurtherTheorems.FrobeniusTheories

variable {k : Type u} [CommRing k]

/-- The inclusion. -/
def inclusion : SeparableFrobenius.Frob k ⥤ᵖ Morita.Frob k where
  obj X := X.toFrob
  map F := F.obj
  map₂ a := a.hom
  mapId X := Iso.refl (𝟙 X.toFrob)
  mapComp F G := Iso.refl (F.obj ≫ G.obj)
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator F G H := by
    change (α_ F.obj G.obj H.obj).hom = 𝟙 _ ≫ 𝟙 (F.obj ≫ G.obj) ▷ H.obj ≫
      (α_ F.obj G.obj H.obj).hom ≫ F.obj ◁ 𝟙 (G.obj ≫ H.obj) ≫ 𝟙 _
    simp
  map₂_left_unitor {X _} F := by
    change (λ_ F.obj).hom = 𝟙 _ ≫ 𝟙 (𝟙 X.toFrob) ▷ F.obj ≫ (λ_ F.obj).hom
    simp
  map₂_right_unitor {_ Y} F := by
    change (ρ_ F.obj).hom = 𝟙 _ ≫ F.obj ◁ 𝟙 (𝟙 Y.toFrob) ≫ (ρ_ F.obj).hom
    simp

/-- **The inclusion is an equivalence.** -/
theorem isBiequivalence_inclusion : (inclusion (k := k)).IsBiequivalence :=
  ⟨fun X => ⟨⟨X⟩, ⟨Bicategory.Equivalence.id X⟩⟩, fun _ _ =>
    { faithful := ⟨fun h => ObjectProperty.hom_ext _ h⟩
      full := ⟨fun a => ⟨⟨a⟩, rfl⟩⟩
      essSurj := ⟨fun F => ⟨⟨F, F.compatible⟩, ⟨Iso.refl F⟩⟩⟩ }⟩

end FurtherTheorems.FrobeniusTheories
