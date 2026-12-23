/-
Adjunctions lift along strict 2-functors that are fully faithful on 2-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.Scalars

/-!
# Lifts of adjunctions

## Main results

* `FurtherProofs.MultifusionClassification.nonempty_adjunction_of_map`: adjunctions lift along
  strict 2-functors that are fully faithful on 2-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right mapFun IsHom)

attribute [local instance 1] StrictBicategory.category

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
  (h₁ : ∀ x y, (Φ.map x y).Full) (h₂ : ∀ x y, (Φ.map x y).Faithful)

include h₂ in
/-- A strict 2-functor that is faithful on 2-morphisms detects identities. -/
theorem eq_one_of_mapFun {a b : B} {f g : a ⟶ b} (e : f = g) {x : Cells B} (hx : IsHom f g x)
    (h : mapFun Φ x = 1) : x = 1 := by
  subst e
  obtain ⟨κ, rfl⟩ := hx
  have := h₂ a b
  rw [(Φ.map a b).map_injective (a₁ := κ) (a₂ := 𝟙 f) (Cells.cell_injective ?_), Cells.cell_id]
  rw [(Φ.map a b).map_id, Cells.cell_id]
  exact h

include h₁ h₂ in
/-- **Adjunctions lift along a strict 2-functor** that is fully faithful on 2-morphisms. -/
theorem nonempty_adjunction_of_map {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : (Φ.map a b).obj f ⊣ (Φ.map b a).obj g) : Nonempty (f ⊣ g) := by
  obtain ⟨η, hη⟩ := (h₁ a a).map_surjective
    (eqToHom (Φ.map_id a) ≫ adj.unit ≫ eqToHom (Φ.map_comp f g).symm)
  obtain ⟨θ, hθ⟩ := (h₁ b b).map_surjective
    (eqToHom (Φ.map_comp g f) ≫ adj.counit ≫ eqToHom (Φ.map_id b).symm)
  replace hη := congrArg Cells.cell hη
  replace hθ := congrArg Cells.cell hθ
  simp only [Cells.cell_comp, Cells.cell_eqToHom, one_mul, mul_one] at hη hθ
  refine ⟨Cells.adjunctionOfCells η θ ?_ ?_⟩
  · refine eq_one_of_mapFun Φ h₂ ((Strict.id_comp f).trans (Strict.comp_id f).symm)
      (((Cells.isHom_cell η).right f).mul (((Cells.isHom_cell θ).left f).congr
        (Strict.assoc _ _ _).symm rfl)) ?_
    rw [map_mul, Cells.mapFun_right, Cells.mapFun_left, hη, hθ]
    exact Cells.cell_left_triangle adj
  · refine eq_one_of_mapFun Φ h₂ ((Strict.comp_id g).trans (Strict.id_comp g).symm)
      (((Cells.isHom_cell η).left g).mul (((Cells.isHom_cell θ).right g).congr
        (Strict.assoc _ _ _) rfl)) ?_
    rw [map_mul, Cells.mapFun_right, Cells.mapFun_left, hη, hθ]
    exact Cells.cell_right_triangle adj

end FurtherProofs.MultifusionClassification
