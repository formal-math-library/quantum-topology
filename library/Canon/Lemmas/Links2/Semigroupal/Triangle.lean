import Canon.CategoryTheory.Monoidal.TensorCategory.Semigroup

/-!
# Computing in a semigroup category

Elementary rules for the tensor product of a semigroup category, and the triangle identity for an
object `e` with an isomorphism `ι : e ⊗ e ≅ e`.
-/

universe v u

open CategoryTheory
open scoped CategoryTheory.Prod

namespace CategoryTheory.SemigroupCategory

variable {C : Type u} [Category.{v} C] [SemigroupCategory C]

theorem map_comp_map {X X' X'' Y Y' Y'' : C} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') :
    tensor.map (f ×ₘ g) ≫ tensor.map (f' ×ₘ g') = tensor.map ((f ≫ f') ×ₘ (g ≫ g')) :=
  (tensor.map_comp _ _).symm

theorem map_id_id (X Y : C) : tensor.map (𝟙 X ×ₘ 𝟙 Y) = 𝟙 (tensor.obj (X, Y)) :=
  tensor.map_id (X, Y)

theorem associator_inv_naturality {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') :
    tensor.map (f ×ₘ tensor.map (g ×ₘ h)) ≫ (associator X' Y' Z').inv =
      (associator X Y Z).inv ≫ tensor.map (tensor.map (f ×ₘ g) ×ₘ h) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact (associator_naturality f g h).symm

/-- The triangle identity for morphisms `r : X ⊗ e ⟶ X` and `l : e ⊗ Y ≅ Y` which come from one
isomorphism `ι : e ⊗ e ≅ e`. -/
theorem triangle {e X Y : C} {ι : tensor.obj (e, e) ⟶ e} {r : tensor.obj (X, e) ⟶ X}
    (l : tensor.obj (e, Y) ≅ Y)
    (hr : tensor.map (r ×ₘ 𝟙 e) = (associator X e e).hom ≫ tensor.map (𝟙 X ×ₘ ι))
    (hl : tensor.map (𝟙 e ×ₘ l.hom) = (associator e e Y).inv ≫ tensor.map (ι ×ₘ 𝟙 Y)) :
    (associator X e Y).hom ≫ tensor.map (𝟙 X ×ₘ l.hom) = tensor.map (r ×ₘ 𝟙 Y) := by
  have key : (associator X e (tensor.obj (e, Y))).hom ≫
      tensor.map (𝟙 X ×ₘ tensor.map (𝟙 e ×ₘ l.hom)) = tensor.map (r ×ₘ 𝟙 _) := by
    rw [← cancel_epi (associator (tensor.obj (X, e)) e Y).hom, ← Category.assoc, ← pentagon, hl]
    have h := associator_naturality r (𝟙 e) (𝟙 Y)
    rw [map_id_id, hr] at h
    rw [← h, Category.assoc, Category.assoc, map_comp_map, Iso.hom_inv_id_assoc, Category.comp_id,
      ← associator_naturality, ← Category.assoc, map_comp_map, Category.comp_id]
  rw [← cancel_epi (tensor.mapIso ((Iso.refl (tensor.obj (X, e))).prod l)).hom]
  change tensor.map (𝟙 _ ×ₘ l.hom) ≫ _ = tensor.map (𝟙 _ ×ₘ l.hom) ≫ _
  rw [map_comp_map, Category.id_comp, Category.comp_id, ← Category.assoc, ← map_id_id,
    associator_naturality, key, map_comp_map, Category.comp_id, Category.id_comp]

end CategoryTheory.SemigroupCategory
