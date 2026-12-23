/-
A turned vertex read on other rows.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.NetVertex

/-!
# A turned vertex on other rows

The created cups of turned words, the lanes with the root last and the rest of an open vertex on
the objects of other rows are, once these rows are carried to the sheeted objects of a turned
vertex, that turned vertex.

## Main results

* `LatticeConjectures.Skein.create_rootLanes_eq_turnedVertex`: the turned vertex on other rows.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace LatticeConjectures.Skein

open Modular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A turned vertex on other rows.** -/
theorem create_rootLanes_eq_turnedVertex {R K₀ A K₁ B K₂ R' K₀' A' K₁' B' K₂' : C × C}
    {n' : 𝟙_ (C × C) ⟶ (K₀' ⊗ (A' ⊗ (K₁' ⊗ (B' ⊗ K₂')))) ⊗ R'}
    {n : 𝟙_ (C × C) ⟶ R ⊗ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂))))}
    {g₀ : K₀' ⟶ K₀} {gA : A' ⟶ A} {g₁ : K₁' ⟶ K₁} {gB : B' ⟶ B} {g₂ : K₂' ⟶ K₂} {gR : R' ⟶ R}
    (hn : n' ≫ ((g₀ ⊗ₘ (gA ⊗ₘ (g₁ ⊗ₘ (gB ⊗ₘ g₂)))) ⊗ₘ gR) = n ≫ rootRotate (θ := θ) R _)
    {κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C} {κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C}
    {κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C} {κ₀' : (tensor C).obj K₀' ⟶ 𝟙_ C}
    {κ₁' : (tensor C).obj K₁' ⟶ 𝟙_ C} {κ₂' : (tensor C).obj K₂' ⟶ 𝟙_ C}
    (h₀ : κ₀' = (tensor C).map g₀ ≫ κ₀) (h₁ : κ₁' = (tensor C).map g₁ ≫ κ₁)
    (h₂ : κ₂' = (tensor C).map g₂ ≫ κ₂) {a a' b b' c c' : C} {φ : 𝟙_ C ⟶ (a' ⊗ b') ⊗ c'}
    {k : 𝟙_ C ⟶ (a ⊗ b) ⊗ c} {ea : a' ⟶ a} {eb : b' ⟶ b} {ec : c' ⟶ c}
    (hφ : φ ≫ ((ea ⊗ₘ eb) ⊗ₘ ec) = k) :
    (φ ≫ create n' _ ≫ rootLanes _ R' _ ≫
        (((α_ _ _ _).inv ≫ vertexBody κ₀' A' κ₁' B' κ₂' a' b' ▷ c') ⊗ₘ 𝟙 _) ≫
          (α_ _ _ _).hom ≫ (α_ _ _ _).hom) ≫
        (((tensor C).map gA ⊗ₘ ea) ⊗ₘ
          (((tensor C).map gB ⊗ₘ eb) ⊗ₘ (ec ⊗ₘ (gR.2 ⊗ₘ gR.1)))) =
      turnedVertex θ n κ₀ κ₁ κ₂ k := by
  obtain ⟨G, hG⟩ : ∃ G, G = g₀ ⊗ₘ (gA ⊗ₘ (g₁ ⊗ₘ (gB ⊗ₘ g₂))) := ⟨_, rfl⟩
  have hbody : vertexBody κ₀' A' κ₁' B' κ₂' a' b' ≫
      (((tensor C).map gA ⊗ₘ ea) ⊗ₘ ((tensor C).map gB ⊗ₘ eb)) =
      ((tensor C).map G ⊗ₘ (ea ⊗ₘ eb)) ≫ vertexBody κ₀ A κ₁ B κ₂ a b := by
    rw [hG, vertexBody_map, h₀, h₁, h₂]
  rw [← hG] at hn
  simp only [turnedVertex, ← hφ, ← hn, Category.assoc, create_map]
  rw [create_naturality_assoc n' ((ea ⊗ₘ eb) ⊗ₘ ec),
    ← MonoidalCategory.id_tensorHom _ ((ea ⊗ₘ eb) ⊗ₘ ec),
    ← MonoidalCategory.tensorHom_id ((tensor C).map (G ⊗ₘ gR)), tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id, rootLanes_naturality_assoc]
  refine congrArg (φ ≫ create n' _ ≫ rootLanes _ R' _ ≫ ·) ?_
  simp only [← associator_naturality, ← Category.assoc]
  refine congrArg (· ≫ _) (congrArg (· ≫ _) ?_)
  simp only [Category.assoc, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]
  rw [associator_inv_naturality_assoc]
  simp only [tensorHom_comp_tensorHom, Category.comp_id, hbody]

end LatticeConjectures.Skein
