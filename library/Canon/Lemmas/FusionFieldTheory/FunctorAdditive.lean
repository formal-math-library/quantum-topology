/-
Functors that split biproducts on objects are additive.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Additivity from the values on objects

A functor into a linear category with finite-dimensional endomorphisms whose values on objects are
those of an additive functor is additive: it keeps zero morphisms, so its comparison map at a double
`X ⊞ X` has a one-sided inverse and so, by dimension, is invertible.

* `CategoryTheory.Linear.comp_eq_id_symm`: one-sided inverses of endomorphisms are two-sided.
* `CategoryTheory.Functor.additive_of_nonempty_iso_obj`: **the functor is additive.**
-/

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace CategoryTheory

variable (k : Type*) [Field k] {D : Type*} [Category D] [Preadditive D] [Linear k D]

/-- A one-sided inverse in finite-dimensional endomorphisms is an inverse. -/
theorem Linear.comp_eq_id_symm {Z : D} [FiniteDimensional k (Z ⟶ Z)] {u v : Z ⟶ Z}
    (h : u ≫ v = 𝟙 Z) : v ≫ u = 𝟙 Z := by
  have hinj : Function.Injective (Linear.leftComp k Z v) := fun x y hxy => by
    simpa [reassoc_of% h] using congrArg (u ≫ ·) hxy
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.1 hinj) (𝟙 Z)
  rw [Linear.leftComp_apply] at hx
  have : u = x := by
    calc u = u ≫ v ≫ x := by rw [hx, Category.comp_id]
      _ = x := by rw [reassoc_of% h]
  rw [this, hx]

/-- **A functor with the values of an additive functor on objects is additive**, if the source has
a zero object and source and target have the sum of each object with itself. -/
theorem Functor.additive_of_nonempty_iso_obj {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] [∀ X : C, HasBinaryBiproduct X X] [∀ Z : D, HasBinaryBiproduct Z Z]
    (G I : C ⥤ D) [I.Additive] [∀ X : C, FiniteDimensional k (G.obj X ⟶ G.obj X)]
    (h : ∀ X : C, Nonempty (G.obj X ≅ I.obj X)) : G.Additive := by
  obtain ⟨θ₀⟩ := h 0
  have h0 : 𝟙 (G.obj (0 : C)) = 0 := by
    rw [← θ₀.hom_inv_id, ← Category.id_comp θ₀.inv, ← I.map_id, id_zero, I.map_zero, zero_comp,
      comp_zero]
  have : G.PreservesZeroMorphisms := ⟨fun X Y => by
    rw [← zero_comp (X := X) (f := (0 : (0 : C) ⟶ Y)) (Y := (0 : C)), G.map_comp,
      ← Category.id_comp (G.map (0 : (0 : C) ⟶ Y)), h0, zero_comp, comp_zero]⟩
  refine ⟨fun {X Y} {f g} => ?_⟩
  obtain ⟨θ⟩ := h (Y ⊞ Y)
  obtain ⟨φ⟩ := h Y
  have : PreservesBinaryBiproduct Y Y I := preservesBinaryBiproduct_of_preservesBiproduct I Y Y
  let e : G.obj (Y ⊞ Y) ≅ G.obj Y ⊞ G.obj Y :=
    θ ≪≫ I.mapBiprod Y Y ≪≫ biprod.mapIso φ.symm φ.symm
  have h' : (e.hom ≫ biprodComparison' G Y Y) ≫ biprodComparison G Y Y ≫ e.inv = 𝟙 _ := by
    have : biprodComparison' G Y Y ≫ biprodComparison G Y Y = 𝟙 _ := by ext <;> simp
    simp [reassoc_of% this]
  have h'' : biprodComparison G Y Y ≫ biprodComparison' G Y Y = 𝟙 _ := by
    simpa using Linear.comp_eq_id_symm k h'
  calc G.map (f + g) = G.map (biprod.lift f g) ≫ G.map (biprod.desc (𝟙 Y) (𝟙 Y)) := by
        rw [← G.map_comp]; simp
    _ = (G.map (biprod.lift f g) ≫ biprodComparison G Y Y) ≫
          biprodComparison' G Y Y ≫ G.map (biprod.desc (𝟙 Y) (𝟙 Y)) := by
        rw [Category.assoc, reassoc_of% h'']
    _ = biprod.lift (G.map f) (G.map g) ≫ biprod.desc (𝟙 _) (𝟙 _) := by
        congr 1 <;> ext <;> simp [← G.map_comp]
    _ = G.map f + G.map g := by simp

end CategoryTheory
