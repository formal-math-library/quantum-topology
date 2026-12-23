/-
The inclusions into a pointwise sum of module 2-functors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.MonadSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSum.Axioms

/-!
# The inclusions into a pointwise sum

The inclusions at all objects with their squares form module transformations into the sum.

* `HigherFusion.ModuleTwoFunctor.PointwiseSum.inclusion`: the transformations.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor.PointwiseSum

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {J : Type*}
  {F : J → ModuleTwoFunctor A B} (S : PointwiseSum F) (j : J)

/-- The inclusions at all objects as a pseudonatural transformation. -/
def inclusionTrans : (F j).toPseudofunctor ⟶ S.sumModule.toPseudofunctor where
  app m := S.left m j
  naturality x := (S.sq x j).symm
  naturality_naturality φ := LegsComm.of_squareComm (S.squareComm_map₂ φ j)
  naturality_id m := by
    have h := LegsComm.of_squareComm (S.squareComm_mapId m j)
    simp only [LegsComm, idNat, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv] at h
    exact h.symm
  naturality_comp f g := by
    have h := LegsComm.of_squareComm (S.squareComm_mapComp f g j)
    simp only [LegsComm, pasteNat, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      whiskerRightIso_inv, whiskerLeftIso_inv] at h
    exact h.symm.trans (by simp; rfl)

/-- **The inclusion of a summand.** -/
def inclusion : F j ⟶ S.sumModule where
  trans := S.inclusionTrans j
  comparison c m := (S.χSq c m j).symm
  comparison_naturality f x := by
    refine (core_cube_iff _ _ _ _ _ _).2 ?_
    have h := S.squareComm_χNat f x j
    rw [← show (B.actNat (idNat f) (S.sq x j).symm).symm = B.actNat (idNat f).symm (S.sq x j) from
      B.actNat_symm _ _] at h
    exact h
  assoc_axiom a b m := by
    refine (core_assocPrism_iff _ _ _ _ _
      (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (S.χSq b m j).symm)
      (B.assocIdNat a b (S.left m j))).2 ?_
    have h := S.squareComm_ω a b m j
    rw [idNat_id_eq_refl, ← show (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (S.χSq b m j).symm).symm =
      B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)).symm (S.χSq b m j) from B.actNat_symm _ _] at h
    exact h
  unit_axiom m := (core_unitPrism_iff _ _ _ _ _).2 (S.squareComm_γ m j)

end HigherFusion.ModuleTwoFunctor.PointwiseSum
