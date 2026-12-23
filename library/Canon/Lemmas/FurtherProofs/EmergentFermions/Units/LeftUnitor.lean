import Canon.Lemmas.Bicategory.OverNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.Transformation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.MiddleCells

/-!
# A left unitor with middle cells

Let `I` be a unit object with a left unitor and a right unitor `r`, for an associative tensor
product. The homomorphism `B ↦ I ⊗ B` is an equivalence on every category of 1-morphisms, so the
transformation `r_I ⊗ B : (I ⊗ I) ⊗ B ⟶ I ⊗ B` comes, up to the associator and an invertible
modification, from a transformation `I ⊗ B ⟶ B`. This is a left unitor with middle cells at the
object `I`.

## Main results

* `FurtherProofs.EmergentFermions.exists_leftUnitor`: the left unitor and its cells.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (U : TensorUnit S)

/-- The transformation `(I ⊗ I) ⊗ B ⟶ I ⊗ (I ⊗ B)` that reassociates. -/
private def assocUnits : (Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp
      (unitMiddleLeft S.tensor U.unit) ⟶
    ((Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp S.tensor).comp
      ((Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp S.tensor) :=
  recast (Pseudofunctor.StrongTrans.preWhisker (Bicategory.Prod.sectR U.unit M).toPseudofunctor
      (assocUnitMiddle U)) rfl (by rw [← comp_assoc, sectR_comp_prod, comp_assoc])
    (fun B => S.assocApp U.unit U.unit B) (fun f => S.assocNat (𝟙 U.unit) (𝟙 U.unit) f)
    HEq.rfl HEq.rfl

/-- The transformation `(I ⊗ I) ⊗ B ⟶ I ⊗ B` that cancels the second factor. -/
private def cancelFirst : (Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp
      (unitMiddleLeft S.tensor U.unit) ⟶
    (Pseudofunctor.id M).comp ((Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp S.tensor) :=
  recast (Pseudofunctor.StrongTrans.preWhisker (Bicategory.Prod.sectR U.unit M).toPseudofunctor
      (rightTensor U)) rfl (by rw [← comp_id_eq_plain, comp_id, id_comp])
    (fun B => S.tensorHom (U.rApp U.unit) (𝟙 B))
    (fun f => S.tensorNat (U.rNat (𝟙 U.unit)) (idNat f)) HEq.rfl HEq.rfl

/-- **Every unit has a left unitor with middle cells at the unit object**, and they are natural in
the other object. -/
theorem exists_leftUnitor :
    ∃ (l : Bicategory.Equivalence ((Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp S.tensor)
        (Pseudofunctor.id M))
      (β : ∀ B, MiddleCell ⟨U.unit, l, U.rightUnitor⟩ (U.rApp U.unit) B), MiddleNatural β := by
  let P := (Bicategory.Prod.sectR U.unit M).toPseudofunctor.comp S.tensor
  have hP (a b : M) : (P.mapFunctor a b).IsEquivalence := (isBiequivalence_tensorUnit U).2 a b
  obtain ⟨l, ⟨m⟩⟩ := exists_equivalenceBetweenEnds P (assocUnits U)
    (fun B => Bicategory.isEquivalence_app S.associator ((U.unit, U.unit), B)) (cancelFirst U)
    fun B => SymBicatGeneral.isEquivalence_tensorHom S
      (Bicategory.isEquivalence_app U.rightUnitor U.unit) (Bicategory.isEquivalence_id B)
  refine ⟨l, fun B => MonoidalBicategory.modIso m B, fun {B B'} f => ?_⟩
  have h : SquareComm (pasteNat ((assocUnits U).naturality f) (P.mapSquare (l.hom.naturality f)))
      ((cancelFirst U).naturality f) (MonoidalBicategory.modIso m B).hom
      (MonoidalBicategory.modIso m B').hom :=
    m.hom.as.naturality f
  rw [MonoidalHomomorphismData.core_sectR_mapSquare] at h
  have s₁ := legsComm_lastNat S f (Iso.refl (𝟙 U.unit)) (Iso.refl (𝟙 U.unit))
  have s₂ := legsComm_refl (S.tensorNat (idNat (𝟙 U.unit)) (l.hom.naturality f))
  have t := legsComm_tensorNat S (legsComm_rNat_id U.unit (U := U)) (legsComm_refl (idNat f))
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₁ t
  exact SquareComm.of_legsComm_iso _ (Iso.refl _) (s₁.pasteNat s₂) t h

end FurtherProofs.EmergentFermions

end
