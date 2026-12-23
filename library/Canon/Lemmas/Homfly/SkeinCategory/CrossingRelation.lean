/-
The crossing relation under isomorphisms and braided functors.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The crossing relation under isomorphisms and braided functors

The linear relation between a braiding and its inverse passes to isomorphic objects and, along a
braided functor, to the images of the crossings.

## Main results

* `Homfly.crossing_congr`: the relation at an isomorphic object.
* `Homfly.map_crossing`: the relation of the images of the crossings.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace Homfly

section General

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The crossing relation passes to an isomorphic object. -/
theorem crossing_congr {x : Rˣ} {z : R} {X Y : C} (e : X ≅ Y)
    (hY : (↑x⁻¹ : R) • (β_ Y Y).hom - (x : R) • (β_ Y Y).inv = z • 𝟙 (Y ⊗ Y)) :
    (↑x⁻¹ : R) • (β_ X X).hom - (x : R) • (β_ X X).inv = z • 𝟙 (X ⊗ X) := by
  have h := congrArg (fun g => (e.hom ⊗ₘ e.hom) ≫ g ≫ (e.inv ⊗ₘ e.inv)) hY
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, tensorHom_comp_tensorHom, e.hom_inv_id, id_tensorHom_id] at h
  have h1 : (e.hom ⊗ₘ e.hom) ≫ (β_ Y Y).hom ≫ (e.inv ⊗ₘ e.inv) = (β_ X X).hom := by
    rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom, e.hom_inv_id,
      id_tensorHom_id, Category.comp_id]
  have h2 : (e.hom ⊗ₘ e.hom) ≫ (β_ Y Y).inv ≫ (e.inv ⊗ₘ e.inv) = (β_ X X).inv := by
    rw [← cancel_epi (β_ X X).hom, ← BraidedCategory.braiding_naturality_assoc,
      Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, e.hom_inv_id, id_tensorHom_id,
      Iso.hom_inv_id]
  rwa [h1, h2] at h

/-- The crossing relation of the image of an object gives that of the images of its crossings. -/
theorem map_crossing {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    (F : D ⥤ C) [F.Braided] (X : D) {x : Rˣ} {z : R}
    (h : (↑x⁻¹ : R) • (β_ (F.obj X) (F.obj X)).hom - (x : R) • (β_ (F.obj X) (F.obj X)).inv =
      z • 𝟙 (F.obj X ⊗ F.obj X)) :
    (↑x⁻¹ : R) • F.map (β_ X X).hom - (x : R) • F.map (β_ X X).inv =
      z • 𝟙 (F.obj (X ⊗ X)) := by
  have h1 : F.map (β_ X X).hom = δ F X X ≫ (β_ (F.obj X) (F.obj X)).hom ≫ μ F X X := by
    rw [← Functor.LaxBraided.braided (F := F) X X, Functor.Monoidal.δ_μ_assoc]
  have h2 : F.map (β_ X X).inv = δ F X X ≫ (β_ (F.obj X) (F.obj X)).inv ≫ μ F X X := by
    rw [← cancel_epi (F.map (β_ X X).hom), ← F.map_comp, Iso.hom_inv_id, F.map_id, h1]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Iso.hom_inv_id_assoc,
      Functor.Monoidal.δ_μ]
  have h3 := congrArg (fun g => δ F X X ≫ g ≫ μ F X X) h
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Functor.Monoidal.δ_μ] at h3
  rwa [← h1, ← h2] at h3

end General

end Homfly
