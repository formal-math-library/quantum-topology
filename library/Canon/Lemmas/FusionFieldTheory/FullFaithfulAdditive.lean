/-
Full and faithful functors out of categories with doubles are additive.
-/
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Full and faithful functors are additive

A full and faithful functor of preadditive categories keeps the zero morphisms, and a double of an
object has jointly monic images of its projections.  So when the source has the sum of each object
with itself the functor is additive: nothing is asked of the target.

* `CategoryTheory.Functor.additive_of_full_of_faithful`: **the functor is additive.**
-/

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]

/-- **A full and faithful functor is additive** when its source has the sum of each object with
itself. -/
theorem additive_of_full_of_faithful [∀ X : C, HasBinaryBiproduct X X] (G : C ⥤ D) [G.Full]
    [G.Faithful] : G.Additive := by
  have h0 : ∀ X Y : C, G.map (0 : X ⟶ Y) = 0 := fun X Y => by
    calc G.map (0 : X ⟶ Y) = G.map ((0 : X ⟶ X) ≫ G.preimage (0 : G.obj X ⟶ G.obj Y)) := by
          rw [zero_comp]
      _ = 0 := by rw [G.map_comp, G.map_preimage, comp_zero]
  refine ⟨fun {X Y} {f g} => ?_⟩
  obtain ⟨e, he⟩ := G.map_surjective (G.map (biprod.fst ≫ biprod.inl : Y ⊞ Y ⟶ Y ⊞ Y) +
    G.map (biprod.snd ≫ biprod.inr))
  have he₁ : e = 𝟙 _ := biprod.hom_ext _ _
    (G.map_injective (by
      rw [G.map_comp, he, Preadditive.add_comp, ← G.map_comp, ← G.map_comp]
      simp [h0]))
    (G.map_injective (by
      rw [G.map_comp, he, Preadditive.add_comp, ← G.map_comp, ← G.map_comp]
      simp [h0]))
  subst he₁
  calc G.map (f + g) = G.map (biprod.lift f g) ≫ G.map (𝟙 (Y ⊞ Y)) ≫
        G.map (biprod.desc (𝟙 Y) (𝟙 Y)) := by
          rw [← G.map_comp, ← G.map_comp, Category.id_comp]
          simp
    _ = G.map f + G.map g := by
      rw [he, Preadditive.add_comp, Preadditive.comp_add]
      simp only [← G.map_comp]
      simp

end CategoryTheory.Functor
