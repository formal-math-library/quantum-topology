import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.UnitSquare

/-!
# Rebracketing around a unit

The two sides of each triangle of associativity and unit transformations carry a horizontal
composite to the same rebracketing.

## Main results

* `HigherFusion.left_rebracket`, `HigherFusion.middle_rebracket`,
  `HigherFusion.right_rebracket`: the three equations.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace HigherFusion

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (F : B ⥤ᵖ C)

/-- The rebracketing of the left triangle. -/
theorem left_rebracket {b b' : B} {c : C} {p : b ⟶ b} (i : p ⟶ 𝟙 b) (f : b ⟶ b')
    (z : F.obj b' ⟶ c) :
    F.map₂ (i ▷ f ≫ (λ_ f).hom) ▷ z =
      ((F.mapComp p f).hom ▷ z ≫ (α_ _ _ _).hom) ≫
        ((F.map₂ i ≫ (F.mapId b).hom) ▷ (F.map f ≫ z) ≫ (λ_ _).hom) := by
  simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_right, F.map₂_left_unitor, Category.assoc,
    Iso.inv_hom_id_assoc, comp_whiskerRight]
  bicategory

/-- The rebracketing of the middle triangle. -/
theorem middle_rebracket {b b' : B} {c : C} (f : b ⟶ b') (z : F.obj b' ⟶ c) :
    F.map₂ (ρ_ f).hom ▷ z =
      ((F.mapComp f (𝟙 b')).hom ▷ z ≫ (α_ _ _ _).hom) ≫
        (𝟙 (F.map f) ▷ (F.map (𝟙 b') ≫ z) ≫
          F.map f ◁ ((F.mapId b').hom ▷ z ≫ (λ_ z).hom)) := by
  simp only [F.map₂_right_unitor, comp_whiskerRight]
  bicategory

/-- The rebracketing of the right triangle. -/
theorem right_rebracket {a b c : C} (f : a ⟶ b) (z : b ⟶ c) :
    (ρ_ (f ≫ z)).hom =
      (𝟙 (f ≫ z) ▷ 𝟙 c ≫ (α_ _ _ _).hom) ≫ (𝟙 f ▷ (z ≫ 𝟙 c) ≫ f ◁ (ρ_ z).hom) := by
  bicategory

end HigherFusion
