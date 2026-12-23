/-
Exchange of a 2-morphism through an adjunction.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Exchange through an adjunction

For an adjunction `F ⊣ G` in a bicategory let `σ : 𝟙 ⟶ F ≫ G` and `h : G ≫ F ⟶ 𝟙`. Inserting `σ`
before `F` and contracting by `h` after it is the transpose of `h` followed by inserting `σ` and
contracting by the counit.

* `HigherFusion.adjunction_insertion_contraction`: the exchange.
* `HigherFusion.adjunction_unit_counit`: the transpose of the counit is the identity.
-/

open CategoryTheory
open scoped Bicategory

namespace HigherFusion

variable {K : Type*} [Bicategory K] {a b : K} {F : a ⟶ b} {G : b ⟶ a}
  (adj : Bicategory.Adjunction F G)

/-- A 2-morphism out of `G ≫ F`, whiskered by `F` on the left. -/
abbrev counitContraction (h : G ≫ F ⟶ 𝟙 b) : (F ≫ G) ≫ F ⟶ F :=
  (α_ _ _ _).hom ≫ F ◁ h ≫ (ρ_ F).hom

/-- A 2-morphism into `F ≫ G`, whiskered by `F` on the right. -/
abbrev insertion (σ : 𝟙 a ⟶ F ≫ G) : F ⟶ (F ≫ G) ≫ F :=
  (λ_ F).inv ≫ σ ▷ F

/-- The transpose of the counit is the identity. -/
theorem adjunction_unit_counit : insertion adj.unit ≫ counitContraction adj.counit = 𝟙 F := by
  calc _ = (λ_ F).inv ≫ Bicategory.leftZigzag adj.unit adj.counit ≫ (ρ_ F).hom := by
        dsimp only [counitContraction, insertion, Bicategory.leftZigzag]; bicategory
    _ = _ := by rw [adj.left_triangle]; simp

/-- **A contraction after an insertion is the transpose followed by the contraction by the
counit.** -/
theorem adjunction_insertion_contraction (σ : 𝟙 a ⟶ F ≫ G) (h : G ≫ F ⟶ 𝟙 b) :
    insertion σ ≫ counitContraction h =
      (insertion adj.unit ≫ counitContraction h) ≫ insertion σ ≫ counitContraction adj.counit := by
  set α := insertion adj.unit ≫ counitContraction h with hα
  have h₁ : G ◁ α ≫ adj.counit = h := by
    calc G ◁ α ≫ adj.counit
        = 𝟙 _ ⊗≫ G ◁ (adj.unit ▷ F) ⊗≫ ((G ≫ F) ◁ h ≫ adj.counit ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
          simp [α, counitContraction]; bicategory
      _ = 𝟙 _ ⊗≫ G ◁ (adj.unit ▷ F) ⊗≫ (adj.counit ▷ (G ≫ F) ≫ 𝟙 b ◁ h) ⊗≫ 𝟙 _ := by
          rw [Bicategory.whisker_exchange]
      _ = 𝟙 _ ⊗≫ Bicategory.rightZigzag adj.unit adj.counit ▷ F ⊗≫ h := by
          dsimp only [Bicategory.rightZigzag]; bicategory
      _ = h := by rw [adj.right_triangle]; bicategory
  calc insertion σ ≫ counitContraction h
      = insertion σ ≫ (α_ _ _ _).hom ≫ F ◁ (G ◁ α ≫ adj.counit) ≫ (ρ_ F).hom := by rw [h₁]
    _ = 𝟙 _ ⊗≫ (σ ▷ F ≫ (F ≫ G) ◁ α) ⊗≫ F ◁ adj.counit ⊗≫ 𝟙 _ := by
        simp [insertion, bicategoricalComp]
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ α ≫ σ ▷ F) ⊗≫ F ◁ adj.counit ⊗≫ 𝟙 _ := by
        rw [Bicategory.whisker_exchange]
    _ = _ := by simp [insertion, counitContraction, bicategoricalComp]

end HigherFusion
