/-
The free transformation of a pointwise split monad.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.TransferAxioms

/-!
# The free transformation to the module 2-functor of a pointwise split monad

The free 1-morphisms with their squares form a module transformation.

* `HigherFusion.ModuleTwoFunctor.PointwiseSplitting.toSplit`: the transformation.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor.PointwiseSplitting

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F : ModuleTwoFunctor A B}
  {P : F ⟶ F} {μ : P ≫ P ⟶ P} {η : 𝟙 F ⟶ P} (S : PointwiseSplitting P μ η)
  [∀ a b : N, IsIdempotentComplete (a ⟶ b)]

/-- The free 1-morphisms as a pseudonatural transformation. -/
def toSplitTrans : F.toPseudofunctor ⟶ S.splitModule.toPseudofunctor where
  app := S.left
  naturality x := (S.sq x).symm
  naturality_naturality φ := LegsComm.of_squareComm (S.squareComm_map₂ φ)
  naturality_id m := by
    have h := LegsComm.of_squareComm (S.squareComm_mapId m)
    simp only [LegsComm, idNat, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv] at h
    exact h.symm
  naturality_comp f g := by
    have h := LegsComm.of_squareComm (S.squareComm_mapComp f g)
    simp only [LegsComm, pasteNat, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      whiskerRightIso_inv, whiskerLeftIso_inv] at h
    exact h.symm.trans (by simp; rfl)

/-- **The free module transformation.** -/
def toSplit : F ⟶ S.splitModule where
  trans := S.toSplitTrans
  comparison c m := (S.χSq c m).symm
  comparison_naturality f x := by
    refine (core_cube_iff _ _ _ _ _ _).2 ?_
    have h := S.squareComm_χNat f x
    rw [← show (B.actNat (idNat f) (S.sq x).symm).symm = B.actNat (idNat f).symm (S.sq x) from
      B.actNat_symm _ _] at h
    exact h
  assoc_axiom a b m := by
    refine (core_assocPrism_iff _ _ _ _ _
      (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (S.χSq b m).symm)
      (B.assocIdNat a b (S.left m))).2 ?_
    have h := S.squareComm_ω a b m
    rw [idNat_id_eq_refl, ← show (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (S.χSq b m).symm).symm =
      B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)).symm (S.χSq b m) from B.actNat_symm _ _] at h
    exact h
  unit_axiom m := (core_unitPrism_iff _ _ _ _ _).2 (S.squareComm_γ m)

end HigherFusion.ModuleTwoFunctor.PointwiseSplitting
