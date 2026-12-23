/-
Module modifications of endofunctors, read on the actions of the objects.
-/
import Canon.Lemmas.Bicategory.InverseSquareSymmetry
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionCommutant
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionExchangeSquare

/-!
# Module modifications and the actions of the objects

The endofunctors of a module 2-category exchange with the actions of the objects. A modification
between two module transformations of endofunctors is a module modification exactly if it commutes
with the exchanges of the two transformations with all these actions.

* `FurtherProofs.EmergentFermions.backCounit`: the counit of the exchange.
* `FurtherProofs.EmergentFermions.isModuleModification_iff_exchangeSquare`: the criterion.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

section Counit

variable (F : LinearModuleEnd k A) (c : C) (m : M)

/-- The other composite of the two exchanges. -/
def backCounit : 𝟙 (F.1.obj (A.actObj c m)) ≅ backApp F c m ≫ F.1.χApp c m :=
  (Reduction.modAppIso (passEquivalence k A).counit ((F, c), m)).symm

/-- The triangle identity at the exchange. -/
theorem leftZigzag_backUnit :
    leftZigzag (backUnit F c m).hom (backCounit F c m).symm.hom =
      (λ_ (F.1.χApp c m)).hom ≫ (ρ_ (F.1.χApp c m)).inv :=
  ((passEquivalence k A).appAdjunction ((F, c), m)).left_triangle

/-- The triangle identity at the inverse exchange. -/
theorem leftZigzag_backCounit :
    leftZigzag (backCounit F c m).hom (backUnit F c m).symm.hom =
      (λ_ (backApp F c m)).hom ≫ (ρ_ (backApp F c m)).inv := by
  have h : rightZigzagIso (backUnit F c m) (backCounit F c m).symm =
      ρ_ (backApp F c m) ≪≫ (λ_ (backApp F c m)).symm :=
    Iso.ext ((passEquivalence k A).appAdjunction ((F, c), m)).right_triangle
  exact (rightZigzagIso_inv _ _).symm.trans (congrArg Iso.inv h)

end Counit

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

/-- **A modification is one of module transformations if and only if it commutes with the exchange
squares of the actions of the objects.** -/
theorem isModuleModification_iff_exchangeSquare {F G : LinearModuleEnd k A} {f g : F ⟶ G}
    (Γ : f.hom.trans ⟶ g.hom.trans) :
    ModuleTwoFunctor.Transformation.IsModuleModification (θ := f.hom) (θ' := g.hom) Γ ↔
      ∀ (c : C) (m : M), LegsComm (exchangeSquare ((comm k A).obj c).1 f m)
        (exchangeSquare ((comm k A).obj c).1 g m) (Γ.as.app (A.actObj c m))
        ((A.actBy c).map₂ (Γ.as.app m)) := by
  refine forall_congr' fun c => forall_congr' fun m => ?_
  have h₁ := isInverseSquare_exchangeSquare f c m
  have h₂ := isInverseSquare_exchangeSquare g c m
  have hχ := F.1.isEquivalence_χApp c m
  refine (eq_comm.trans (legsComm_iff_inv _ _ _ _).symm).trans
    ⟨h₁.legs hχ h₂, IsInverseSquare.legs (isEquivalence_backApp F c m)
      (h₁.swap hχ (leftZigzag_backUnit F c m) (leftZigzag_backUnit G c m))
      (h₂.swap hχ (leftZigzag_backUnit F c m) (leftZigzag_backUnit G c m))⟩

end FurtherProofs.EmergentFermions

end
