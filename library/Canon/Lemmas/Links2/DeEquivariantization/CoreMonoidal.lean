/-
Monoidal functors to a category with a faithful lax monoidal functor.
-/
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal functors to a category with a faithful lax monoidal functor

Let `U` be a faithful lax monoidal functor whose comparisons `U M ⊗ U N ⟶ U (M ⊗ N)` are
epimorphisms. Isomorphisms `H X ⊗ H Y ≅ H (X ⊗ Y)` and `𝟙 ≅ H 𝟙` form a monoidal structure of the
functor `H` if they lie under a lax monoidal structure of the composite of `H` with `U`.

* `Published2.DeEquivariantization.coreMonoidalOfComp`: this monoidal structure.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

noncomputable section

namespace Published2.DeEquivariantization

variable {C M D : Type*} [Category* C] [MonoidalCategory C] [Category* M] [MonoidalCategory M]
  [Category* D] [MonoidalCategory D] {H : C ⥤ M} {U : M ⥤ D} [U.Faithful] [U.LaxMonoidal]
  [L : (H ⋙ U).LaxMonoidal] {e : 𝟙_ M ≅ H.obj (𝟙_ C)}
  {m : ∀ X Y, H.obj X ⊗ H.obj Y ≅ H.obj (X ⊗ Y)}
  (he : ε U ≫ U.map e.hom = ε (H ⋙ U))
  (hm : ∀ X Y, μ U (H.obj X) (H.obj Y) ≫ U.map (m X Y).hom = μ (H ⋙ U) X Y)
  (h : ∀ X Y, Epi (μ U X Y))
  (h' : ∀ X Y Z, Epi (μ U (H.obj X) (H.obj Y) ▷ U.obj (H.obj Z)))

include hm h

private theorem natural_left {X X' : C} (f : X ⟶ X') (Y : C) :
    H.map f ▷ H.obj Y ≫ (m X' Y).hom = (m X Y).hom ≫ H.map (f ▷ Y) := by
  have := h (H.obj X) (H.obj Y)
  refine U.map_injective ((cancel_epi (μ U (H.obj X) (H.obj Y))).1 ?_)
  rw [Functor.map_comp, Functor.map_comp, ← μ_natural_left_assoc, hm, reassoc_of% hm]
  exact μ_natural_left (H ⋙ U) f Y

private theorem natural_right {Y Y' : C} (X : C) (f : Y ⟶ Y') :
    H.obj X ◁ H.map f ≫ (m X Y').hom = (m X Y).hom ≫ H.map (X ◁ f) := by
  have := h (H.obj X) (H.obj Y)
  refine U.map_injective ((cancel_epi (μ U (H.obj X) (H.obj Y))).1 ?_)
  rw [Functor.map_comp, Functor.map_comp, ← μ_natural_right_assoc, hm, reassoc_of% hm]
  exact μ_natural_right (H ⋙ U) X f

include h' in
private theorem associativity' (X Y Z : C) :
    (m X Y).hom ▷ H.obj Z ≫ (m (X ⊗ Y) Z).hom ≫ H.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ H.obj X ◁ (m Y Z).hom ≫ (m X (Y ⊗ Z)).hom := by
  have := h (H.obj X ⊗ H.obj Y) (H.obj Z)
  have := h' X Y Z
  refine U.map_injective ((cancel_epi (μ U (H.obj X ⊗ H.obj Y) (H.obj Z))).1
    ((cancel_epi (μ U (H.obj X) (H.obj Y) ▷ U.obj (H.obj Z))).1 ?_))
  simp only [Functor.map_comp]
  rw [← μ_natural_left_assoc, ← comp_whiskerRight_assoc, hm, reassoc_of% hm,
    Functor.LaxMonoidal.associativity_assoc, ← μ_natural_right_assoc,
    ← whiskerLeft_comp_assoc, hm, hm]
  exact Functor.LaxMonoidal.associativity (H ⋙ U) X Y Z

omit h
include he

private theorem left_unitality' (X : C) :
    (λ_ (H.obj X)).hom = e.hom ▷ H.obj X ≫ (m (𝟙_ C) X).hom ≫ H.map (λ_ X).hom := by
  have h₁ := Functor.LaxMonoidal.left_unitality U (H.obj X)
  have : IsIso (ε U ▷ U.obj (H.obj X) ≫ μ U (𝟙_ M) (H.obj X)) := by
    rw [← Category.assoc] at h₁
    exact IsIso.of_isIso_fac_right h₁.symm
  refine U.map_injective
    ((cancel_epi (ε U ▷ U.obj (H.obj X) ≫ μ U (𝟙_ M) (H.obj X))).1 ?_)
  simp only [Functor.map_comp, Category.assoc]
  rw [← h₁, ← μ_natural_left_assoc, ← comp_whiskerRight_assoc, he, reassoc_of% hm]
  exact Functor.LaxMonoidal.left_unitality (H ⋙ U) X

private theorem right_unitality' (X : C) :
    (ρ_ (H.obj X)).hom = H.obj X ◁ e.hom ≫ (m X (𝟙_ C)).hom ≫ H.map (ρ_ X).hom := by
  have h₁ := Functor.LaxMonoidal.right_unitality U (H.obj X)
  have : IsIso (U.obj (H.obj X) ◁ ε U ≫ μ U (H.obj X) (𝟙_ M)) := by
    rw [← Category.assoc] at h₁
    exact IsIso.of_isIso_fac_right h₁.symm
  refine U.map_injective
    ((cancel_epi (U.obj (H.obj X) ◁ ε U ≫ μ U (H.obj X) (𝟙_ M))).1 ?_)
  simp only [Functor.map_comp, Category.assoc]
  rw [← h₁, ← μ_natural_right_assoc, ← whiskerLeft_comp_assoc, he, reassoc_of% hm]
  exact Functor.LaxMonoidal.right_unitality (H ⋙ U) X

omit he hm

variable (e m) in
/-- The monoidal structure of a functor that lies under a lax monoidal structure of its composite
with a faithful functor. -/
abbrev coreMonoidalOfComp : H.CoreMonoidal where
  εIso := e
  μIso := m
  μIso_hom_natural_left := natural_left hm h
  μIso_hom_natural_right := natural_right hm h
  associativity := associativity' hm h h'
  left_unitality := left_unitality' he hm
  right_unitality := right_unitality' he hm

end Published2.DeEquivariantization

end
