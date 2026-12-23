/-
Module functors and module transformations on the regular module category of a monoidal
category.
-/
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Module functors on the regular module category

Let a monoidal category `X` act on `Y` from the left. A module functor `F` from `X` to `Y` is
`c ↦ c ⊙ₗ F 𝟙`, and the module transformations between two functors `c ↦ c ⊙ₗ n` and
`c ↦ c ⊙ₗ n'` are the morphisms `n ⟶ n'`.
-/

namespace Published3.BraidedMorita

open CategoryTheory MonoidalCategory MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

open scoped MonoidalLeftAction

variable {X : Type*} [Category X] [MonoidalCategory X] {Y : Type*} [Category Y]
  [MonoidalLeftAction X Y]

/-- A natural family `c ⊙ₗ n ⟶ c ⊙ₗ n'` compatible with the associators is the action on one
morphism `n ⟶ n'`. -/
theorem existsUnique_of_regular {n n' : Y} (η : ∀ c : X, c ⊙ₗ n ⟶ c ⊙ₗ n')
    (h1 : ∀ {c c' : X} (f : c ⟶ c'), f ⊵ₗ n ≫ η c' = η c ≫ f ⊵ₗ n')
    (h2 : ∀ c c' : X, (αₗ c c' n).hom ≫ c ⊴ₗ η c' = η (c ⊗ c') ≫ (αₗ c c' n').hom) :
    ∃! f : n ⟶ n', ∀ c : X, c ⊴ₗ f = η c := by
  refine ⟨(λₗ[X] n).inv ≫ η (𝟙_ X) ≫ (λₗ[X] n').hom, fun c => ?_, fun f hf => ?_⟩
  · have h3 := h2 c (𝟙_ X)
    have h4 := h1 (ρ_ c).hom
    have h5 : (ρ_ c).hom ⊵ₗ n = (αₗ c (𝟙_ X) n).hom ≫ c ⊴ₗ (λₗ[X] n).hom := by simp
    have h6 : (ρ_ c).hom ⊵ₗ n' = (αₗ c (𝟙_ X) n').hom ≫ c ⊴ₗ (λₗ[X] n').hom := by simp
    rw [h6, ← reassoc_of% h3, h5, Category.assoc, cancel_epi] at h4
    rw [MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp, ← h4,
      MonoidalLeftAction.actionHomRight_inv_hom_assoc]
  · rw [← hf]
    simp

/-- A module functor `F` on the regular module category is `c ↦ c ⊙ₗ F 𝟙`. -/
theorem exists_iso_of_regular_aux (F : X ⥤ Y) [F.LeftLinear X] :
    ∃ e : ∀ c : X, c ⊙ₗ F.obj (𝟙_ X) ≅ F.obj c,
      (∀ {c c' : X} (f : c ⟶ c'),
        f ⊵ₗ F.obj (𝟙_ X) ≫ (e c').hom = (e c).hom ≫ F.map f) ∧
      ∀ c c' : X, (αₗ c c' (F.obj (𝟙_ X))).hom ≫ c ⊴ₗ (e c').hom =
        (e (c ⊗ c')).hom ≫ δₗ F c c' := by
  refine ⟨fun c => (Functor.LeftLinear.μₗIso F c (𝟙_ X)) ≪≫ F.mapIso (ρ_ c), fun {c c'} f => ?_,
    fun c c' => ?_⟩
  · have h : F.map (f ▷ 𝟙_ X) ≫ F.map (ρ_ c').hom = F.map (ρ_ c).hom ≫ F.map f := by
      rw [← F.map_comp, ← F.map_comp, MonoidalCategory.rightUnitor_naturality]
    change f ⊵ₗ F.obj (𝟙_ X) ≫ μₗ F c' (𝟙_ X) ≫ F.map (ρ_ c').hom =
      (μₗ F c (𝟙_ X) ≫ F.map (ρ_ c).hom) ≫ F.map f
    rw [Functor.LaxLeftLinear.μₗ_naturality_left_assoc, Category.assoc]
    exact congrArg (μₗ F c (𝟙_ X) ≫ ·) h
  · have h1 := μₗ_associativity F c c' (𝟙_ X)
    have h2 := μₗ_naturality_right F c (ρ_ c').hom
    have h3 : F.map (ρ_ (c ⊗ c')).hom =
        F.map (α_ c c' (𝟙_ X)).hom ≫ F.map (c ◁ (ρ_ c').hom) := by
      rw [← F.map_comp, ← MonoidalCategory.rightUnitor_tensor_hom]
    change (αₗ c c' (F.obj (𝟙_ X))).hom ≫ c ⊴ₗ (μₗ F c' (𝟙_ X) ≫ F.map (ρ_ c').hom) =
      (μₗ F (c ⊗ c') (𝟙_ X) ≫ F.map (ρ_ (c ⊗ c')).hom) ≫ δₗ F c c'
    refine (Iso.eq_comp_inv (Functor.LeftLinear.μₗIso F c c')).2 ?_
    change ((αₗ c c' (F.obj (𝟙_ X))).hom ≫ c ⊴ₗ (μₗ F c' (𝟙_ X) ≫ F.map (ρ_ c').hom)) ≫
      μₗ F c c' = μₗ F (c ⊗ c') (𝟙_ X) ≫ F.map (ρ_ (c ⊗ c')).hom
    rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, Category.assoc, h2, h3]
    have h4 := congrArg (· ≫ F.map (c ◁ (ρ_ c').hom)) h1
    simp only [Category.assoc] at h4
    exact h4.symm

/-- A module functor `F` on the regular module category is isomorphic to `c ↦ c ⊙ₗ F 𝟙`, by a module
transformation. -/
theorem exists_iso_of_regular (F : X ⥤ Y) [F.LeftLinear X] :
    ∃ e : (curriedAction X Y).flip.obj (F.obj (𝟙_ X)) ≅ F, ∀ c c' : X,
      e.hom.app (c ⊗ c') ≫ δₗ F c c' = (αₗ c c' (F.obj (𝟙_ X))).hom ≫ c ⊴ₗ e.hom.app c' := by
  obtain ⟨e, h, h'⟩ := exists_iso_of_regular_aux F
  exact ⟨NatIso.ofComponents e h, fun c c' => (h' c c').symm⟩

end Published3.BraidedMorita
