/-
A mirrored vertex read on other rows.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.BentMirror
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.NetVertex

/-!
# A mirrored vertex on other rows

The created word with the root last, its lanes and the rest of an open vertex on the objects of
other rows are, once these rows are carried to the sheeted objects of a mirrored vertex, that
mirrored vertex. The lanes at the head of an edge commute with morphisms of what they read.

## Main results

* `LatticeConjectures.Skein.headLanes_naturality`: naturality of the lanes at a head.
* `LatticeConjectures.Skein.create_passFirst_eq_mirroredVertex`: the mirrored vertex on other
  rows.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace LatticeConjectures.Skein

open Modular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The passage of a sheeted object and an object is natural in both. -/
theorem half_map {p q : C × C} (g : p ⟶ q) {a b : C} (f : a ⟶ b) :
    ((tensor C).map g ⊗ₘ f) ≫ (half q b).hom = (half p a).hom ≫ (f ⊗ₘ (tensor C).map g) := by
  rw [tensorHom_def, Category.assoc, half_naturality, ← Category.assoc, half_naturality_left,
    Category.assoc, ← tensorHom_def']

/-- The lanes at the head of an edge are natural. -/
theorem headLanes_naturality {q q' : C × C} (g : q ⟶ q') {a a' : C} (f : a ⟶ a') :
    ((tensor C).map g ⊗ₘ f) ≫ headLanes q' a' = headLanes q a ≫ (f ⊗ₘ (g.2 ⊗ₘ g.1)) := by
  rw [headLanes, headLanes, ← Category.assoc, half_map, Category.assoc, Category.assoc,
    ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  exact congrArg (fun t => _ ≫ (f ⊗ₘ t)) (BraidedCategory.braiding_inv_naturality g.1 g.2)

/-- The lanes of a mirrored vertex are natural in all their objects. -/
@[reassoc]
theorem passFirst_tensorHom {q q' Z Z' : C × C} (g : q ⟶ q') (h : Z ⟶ Z') {M M' c c' : C}
    (f : M ⟶ M') (l : c ⟶ c') :
    ((tensor C).map (g ⊗ₘ h) ⊗ₘ (f ⊗ₘ l)) ≫ passFirst q' Z' M' c' =
      passFirst q Z M c ≫ (((tensor C).map g ⊗ₘ f) ⊗ₘ ((tensor C).map h ⊗ₘ l)) := by
  rw [tensorHom_def, Category.assoc, passFirst_naturality, passFirst_map_assoc,
    tensorHom_comp_tensorHom, ← tensorHom_def, ← tensorHom_def]

/-- **A mirrored vertex on other rows.** -/
theorem create_passFirst_eq_mirroredVertex {Z K₀ A K₁ B K₂ Z' K₀' A' K₁' B' K₂' : C × C}
    {n' : 𝟙_ (C × C) ⟶ (K₀' ⊗ (A' ⊗ (K₁' ⊗ (B' ⊗ K₂')))) ⊗ Z'}
    {n : 𝟙_ (C × C) ⟶ (K₀ ⊗ (A ⊗ (K₁ ⊗ (B ⊗ K₂)))) ⊗ Z}
    {g₀ : K₀' ⟶ K₀} {gA : A' ⟶ A} {g₁ : K₁' ⟶ K₁} {gB : B' ⟶ B} {g₂ : K₂' ⟶ K₂} {gZ : Z' ⟶ Z}
    (hn : n' ≫ ((g₀ ⊗ₘ (gA ⊗ₘ (g₁ ⊗ₘ (gB ⊗ₘ g₂)))) ⊗ₘ gZ) = n)
    {κ₀ : (tensor C).obj K₀ ⟶ 𝟙_ C} {κ₁ : (tensor C).obj K₁ ⟶ 𝟙_ C}
    {κ₂ : (tensor C).obj K₂ ⟶ 𝟙_ C} {κ₀' : (tensor C).obj K₀' ⟶ 𝟙_ C}
    {κ₁' : (tensor C).obj K₁' ⟶ 𝟙_ C} {κ₂' : (tensor C).obj K₂' ⟶ 𝟙_ C}
    (h₀ : κ₀' = (tensor C).map g₀ ≫ κ₀) (h₁ : κ₁' = (tensor C).map g₁ ≫ κ₁)
    (h₂ : κ₂' = (tensor C).map g₂ ≫ κ₂) {a a' b b' c c' : C} {φ : 𝟙_ C ⟶ (a' ⊗ b') ⊗ c'}
    {k : 𝟙_ C ⟶ (a ⊗ b) ⊗ c} {ea : a' ⟶ a} {eb : b' ⟶ b} {ec : c' ⟶ c}
    (hφ : φ ≫ ((ea ⊗ₘ eb) ⊗ₘ ec) = k) :
    (φ ≫ create n' _ ≫ passFirst _ Z' _ c' ≫
        vertexBody κ₀' A' κ₁' B' κ₂' a' b' ▷ _ ≫ (α_ _ _ _).hom) ≫
        (((tensor C).map gA ⊗ₘ ea) ⊗ₘ
          (((tensor C).map gB ⊗ₘ eb) ⊗ₘ ((tensor C).map gZ ⊗ₘ ec))) =
      mirroredVertex n κ₀ κ₁ κ₂ k := by
  obtain ⟨G, hG⟩ : ∃ G, G = g₀ ⊗ₘ (gA ⊗ₘ (g₁ ⊗ₘ (gB ⊗ₘ g₂))) := ⟨_, rfl⟩
  have hbody : vertexBody κ₀' A' κ₁' B' κ₂' a' b' ≫
      (((tensor C).map gA ⊗ₘ ea) ⊗ₘ ((tensor C).map gB ⊗ₘ eb)) =
      ((tensor C).map G ⊗ₘ (ea ⊗ₘ eb)) ≫ vertexBody κ₀ A κ₁ B κ₂ a b := by
    rw [hG, vertexBody_map, h₀, h₁, h₂]
  rw [← hG] at hn
  simp only [mirroredVertex, ← hφ, ← hn, Category.assoc, create_map]
  conv_rhs => rw [create_naturality_assoc, ← tensorHom_def'_assoc, passFirst_tensorHom_assoc]
  refine congrArg (φ ≫ create n' _ ≫ passFirst _ Z' _ c' ≫ ·) ?_
  rw [← associator_naturality, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (α_ _ _ _).hom) ?_
  rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, hbody]

end LatticeConjectures.Skein
