/-
Negatives of cells between half-braidings.
-/
import Canon.Lemmas.Bicategory.HomomorphismScalar
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Involutive

/-!
# Negative cells

In a linear monoidal bicategory the negative of a cell over a 1-morphism is a cell over it.

* `FurtherProofs.EmergentFermions.negCell`: the negative of a cell.
* `FurtherProofs.EmergentFermions.CellsCommute.neg`: negatives commute with the same 1-morphisms.
* `FurtherProofs.EmergentFermions.CellsPaste.neg_left`, `CellsPaste.neg_right`: a pasting with one
  negative is the negative of the pasting.
* `FurtherProofs.EmergentFermions.IsInvolutive.neg`: the negative of an involutive cell is
  involutive.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] [∀ a b : D, Preadditive (a ⟶ b)] {k : Type*} [Field k]
  [∀ a b : D, Linear k (a ⟶ b)]

section Family

variable {S : TensorAssociator D} {a a' : D} {h : BraidFamily S a} {h' : BraidFamily S a'}
  {f : a ⟶ a'} {x y : D}

/-- The negative of a cell. -/
def negCell (γ : CellAt h h' f x) : CellAt h h' f x where
  hom := -γ.hom
  inv := -γ.inv
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The negatives of cells that commute with a 1-morphism do. -/
theorem CellsCommute.neg [LocallyLinear k D] {n : FamilySquares S h} {n' : FamilySquares S h'}
    {g : x ⟶ y} {γ : CellAt h h' f x} {δ : CellAt h h' f y} (H : CellsCommute n n' g γ δ) :
    CellsCommute n n' g (negCell γ) (negCell δ) := by
  unfold CellsCommute at *
  simp only [negCell]
  rw [← neg_one_smul k γ.hom, ← neg_one_smul k δ.hom, LocallyLinear.whiskerLeft_smul,
    LocallyLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, H]

/-- The negative of an involutive cell is involutive. -/
theorem IsInvolutive.neg [LocallyLinear k D] {s : a ⟶ a} {μ : s ≫ s ≅ 𝟙 a} {γ : CellAt h h s y}
    (H : IsInvolutive μ γ) : IsInvolutive μ (negCell γ) := by
  have h₁ : (compCellAt (negCell γ) (negCell γ)).hom = (compCellAt γ γ).hom := by
    have h₂ : (negCell γ).hom = (-1 : k) • γ.hom := (neg_one_smul k _).symm
    simp only [compCellAt, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, h₂,
      LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul, mul_neg_one, neg_neg, one_smul]
  rw [IsInvolutive, h₁]
  exact H

end Family

variable {MD : MonoidalBicategory D} {a a' : D} {h : BraidFamily MD.toTensorAssociator a}
  {h' : BraidFamily MD.toTensorAssociator a'} {f : a ⟶ a'} {x y : D}
  {R : ∀ x y, MonoidalityCell MD.toTensorAssociator h x y}
  {R' : ∀ x y, MonoidalityCell MD.toTensorAssociator h' x y} {γ : CellAt h h' f x}
  {δ : CellAt h h' f y} {ε : CellAt h h' f (MD.tensorObj x y)}

/-- Pasting with the negative of the first cell. -/
theorem CellsPaste.neg_left (hD : MD.IsLinear k) (H : CellsPaste R R' γ δ ε) :
    CellsPaste R R' (negCell γ) δ (negCell ε) := by
  have := hD.toLocallyLinear
  have h₁ : (MD.tensorNat (negCell γ) (idNat (𝟙 y))).hom =
      (-1 : k) • (MD.tensorNat γ (idNat (𝟙 y))).hom := by
    have h₂ := hD.map₂_smul_left (-1) γ.hom (idNat (𝟙 y)).hom
    rw [neg_one_smul k γ.hom] at h₂
    refine (congrArg (fun t => _ ≫ t ≫ _) h₂).trans ?_
    rw [Linear.smul_comp, Linear.comp_smul]
    rfl
  have h₂ : (negCell ε).hom = (-1 : k) • ε.hom := (neg_one_smul k _).symm
  unfold CellsPaste at *
  simp only [pasteNat, Iso.trans_hom, whiskerRightIso_hom, h₁, h₂,
    LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, whiskerLeftIso_hom] at H ⊢
  rw [H]

/-- Pasting with the negative of the second cell. -/
theorem CellsPaste.neg_right (hD : MD.IsLinear k) (H : CellsPaste R R' γ δ ε) :
    CellsPaste R R' γ (negCell δ) (negCell ε) := by
  have := hD.toLocallyLinear
  have h₁ : (MD.tensorNat (idNat (𝟙 x)) (negCell δ)).hom =
      (-1 : k) • (MD.tensorNat (idNat (𝟙 x)) δ).hom := by
    have h₂ := hD.map₂_smul_right (-1) (idNat (𝟙 x)).hom δ.hom
    rw [neg_one_smul k δ.hom] at h₂
    refine (congrArg (fun t => _ ≫ t ≫ _) h₂).trans ?_
    rw [Linear.smul_comp, Linear.comp_smul]
    rfl
  have h₂ : (negCell ε).hom = (-1 : k) • ε.hom := (neg_one_smul k _).symm
  unfold CellsPaste at *
  simp only [pasteNat, Iso.trans_hom, whiskerRightIso_hom, h₁, h₂,
    LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, whiskerLeftIso_hom] at H ⊢
  rw [H]

end FurtherProofs.EmergentFermions
