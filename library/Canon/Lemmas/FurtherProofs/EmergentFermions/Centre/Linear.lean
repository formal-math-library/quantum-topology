/-
The linear structure of the bicategory of half-braided objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.LinearCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Central

/-!
# The half-braided objects are the linear Drinfeld centre

* `FurtherProofs.EmergentFermions.preadditiveHalfBraided`,
  `FurtherProofs.EmergentFermions.linearHalfBraided`: 2-morphisms of the centre are added and
  scaled as those below.
* `FurtherProofs.EmergentFermions.CentreLaws.isLinearDrinfeldCentre`.
-/

universe w v u w₀

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C} {k : Type w₀} [Field k]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] (hC : MC.IsLinear k)

section Cells

variable {a a' : C} {h : BraidFamily MC.toTensorAssociator a}
  {h' : BraidFamily MC.toTensorAssociator a'} {f g : a ⟶ a'}
  {γ : CellOver MC.toTensorAssociator h h' f} {δ : CellOver MC.toTensorAssociator h h' g}
  {η θ : f ⟶ g}

include hC

/-- Linear combinations of 2-morphisms of the centre are 2-morphisms of the centre. -/
theorem cellCompatible_add_smul (hη : CellCompatible γ δ η) (hθ : CellCompatible γ δ θ) (c : k) :
    CellCompatible γ δ (η + c • θ) := by
  have := hC.toLocallyLinear
  intro x
  have h₁ : rightMap₂ (S := MC.toTensorAssociator) (η + c • θ) x =
      rightMap₂ η x + c • rightMap₂ θ x := hC.map₂_add_smul_left η θ (𝟙 (𝟙 x)) c
  have h₂ : leftMap₂ (S := MC.toTensorAssociator) x (η + c • θ) =
      leftMap₂ x η + c • leftMap₂ x θ := hC.map₂_add_smul_right (𝟙 (𝟙 x)) η θ c
  rw [h₁, h₂, LocallyLinear.add_whiskerRight (k := k), LocallyLinear.whiskerLeft_add (k := k),
    LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul, Preadditive.add_comp,
    Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, hη x, hθ x]

/-- The zero 2-morphism is one of the centre. -/
theorem cellCompatible_zero : CellCompatible γ δ 0 := by
  have := hC.toLocallyLinear
  intro x
  have h₁ := hC.map₂_add_smul_left (0 : f ⟶ g) 0 (𝟙 (𝟙 x)) 1
  have h₂ := hC.map₂_add_smul_right (𝟙 (𝟙 x)) (0 : f ⟶ g) 0 1
  rw [one_smul, add_zero, one_smul, left_eq_add] at h₁ h₂
  have h₃ := LocallyLinear.smul_whiskerRight (0 : k) (rightMap₂ (0 : f ⟶ g) x) (h' x)
  have h₄ := LocallyLinear.whiskerLeft_smul (h x) (0 : k) (leftMap₂ x (0 : f ⟶ g))
  rw [zero_smul, zero_smul] at h₃ h₄
  have h₁' : rightMap₂ (S := MC.toTensorAssociator) (0 : f ⟶ g) x = 0 := h₁
  have h₂' : leftMap₂ (S := MC.toTensorAssociator) x (0 : f ⟶ g) = 0 := h₂
  rw [h₁', h₂', h₃, h₄, Limits.zero_comp, Limits.comp_zero]

end Cells

/-- The 2-morphisms of the centre between two of its 1-morphisms. -/
def compatibleSubmodule {X Y : HalfBraided MC} (f g : X ⟶ Y) :
    Submodule k (TwoHalfBraiding.Hom.hom f ⟶ TwoHalfBraiding.Hom.hom g) where
  carrier := {η | CellCompatible (TwoHalfBraiding.Hom.cell f) (TwoHalfBraiding.Hom.cell g) η}
  add_mem' {η θ} hη hθ := by
    have h := cellCompatible_add_smul hC hη hθ 1
    rwa [one_smul] at h
  zero_mem' := cellCompatible_zero hC
  smul_mem' c η hη := by
    have h := cellCompatible_add_smul hC (cellCompatible_zero hC) hη c
    rwa [zero_add] at h

/-- The categories of 1-morphisms of the centre are preadditive. -/
abbrev preadditiveHalfBraided (X Y : HalfBraided MC) : Preadditive (X ⟶ Y) where
  homGroup f g := inferInstanceAs (AddCommGroup (compatibleSubmodule hC f g))
  add_comp _ _ _ η θ ι := Subtype.ext (Preadditive.add_comp _ _ _ η.1 θ.1 ι.1)
  comp_add _ _ _ η θ ι := Subtype.ext (Preadditive.comp_add _ _ _ η.1 θ.1 ι.1)

/-- The categories of 1-morphisms of the centre are linear. -/
abbrev linearHalfBraided (X Y : HalfBraided MC) :
    letI := preadditiveHalfBraided hC X Y; Linear k (X ⟶ Y) :=
  letI := preadditiveHalfBraided hC X Y
  { homModule f g := inferInstanceAs (Module k (compatibleSubmodule hC f g))
    smul_comp _ _ _ r η θ := Subtype.ext (Linear.smul_comp _ _ _ r η.1 θ.1)
    comp_smul _ _ _ η r θ := Subtype.ext (Linear.comp_smul _ _ _ η.1 r θ.1) }

/-- **The half-braided objects are the linear Drinfeld centre.** -/
theorem CentreLaws.isLinearDrinfeldCentre (L : CentreLaws MC) :
    letI := preadditiveHalfBraided hC
    letI := linearHalfBraided hC
    IsLinearDrinfeldCentre L.braided k MC :=
  letI := preadditiveHalfBraided hC
  letI := linearHalfBraided hC
  isLinearDrinfeldCentre_of_isDrinfeldCentre hC L.isDrinfeldCentre_central
    ⟨fun _ _ => ⟨fun {_ _ _ _} => rfl⟩, fun _ _ => ⟨fun _ _ => rfl⟩⟩

end FurtherProofs.EmergentFermions
