import Canon.Lemmas.Bicategory.OverNatural
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.Checks.MonoidalBicategory.TwoUnitors
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.Transformation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.Cells

/-!
# A right unitor with middle cells

Let `I` be a unit object with a left unitor `l` and a right unitor, for an associative tensor
product. The homomorphism `A ↦ A ⊗ I` is an equivalence on every category of 1-morphisms, so the
transformation `(A ⊗ I) ⊗ I ⟶ A ⊗ I` that reassociates and cancels the last factors by `l` comes, up
to an invertible modification, from a transformation `A ⊗ I ⟶ A`. This is a right unitor with middle
cells beside the object `I`.

## Main results

* `FurtherProofs.EmergentFermions.exists_rightUnitor`: the right unitor and its cells.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

/-- The transformation `(A ⊗ I) ⊗ I ⟶ A ⊗ I` that reassociates and cancels the last factors. -/
private def cancelLast (U : TensorUnit S) :
    ((Bicategory.Prod.sectL M U.unit).toPseudofunctor.comp S.tensor).comp
        ((Bicategory.Prod.sectL M U.unit).toPseudofunctor.comp S.tensor) ⟶
      (Pseudofunctor.id M).comp
        ((Bicategory.Prod.sectL M U.unit).toPseudofunctor.comp S.tensor) :=
  recast (Pseudofunctor.StrongTrans.preWhisker (Bicategory.Prod.sectL M U.unit).toPseudofunctor
      (assocUnitMiddle U ≫ tensorLeft U))
    (by rw [unitMiddleLeft, ← comp_assoc, sectL_comp_prod, comp_assoc])
    (by rw [← comp_id_eq_plain, comp_id, id_comp])
    (fun A => S.assocApp A U.unit U.unit ≫ S.tensorHom (𝟙 A) (U.lApp U.unit))
    (fun f => pasteNat (S.assocNat f (𝟙 U.unit) (𝟙 U.unit))
      (S.tensorNat (idNat f) (U.lNat (𝟙 U.unit)))) HEq.rfl HEq.rfl

/-- **Every unit has a right unitor with middle cells beside the unit object**, and they are natural
in the other object. -/
theorem exists_rightUnitor (U : TensorUnit S) :
    ∃ (r : Bicategory.Equivalence ((Bicategory.Prod.sectL M U.unit).toPseudofunctor.comp S.tensor)
        (Pseudofunctor.id M))
      (e : ∀ A, MiddleCell ⟨U.unit, U.leftUnitor, r⟩ (r.hom.app A) U.unit),
      ∀ {A A' : M} (f : A ⟶ A'),
        SquareComm
          (pasteNat (firstNat S f U.unit U.unit)
            (S.tensorNat (idNat f) (idNat (U.lApp U.unit)).symm))
          (S.tensorNat (r.hom.naturality f) (idNat (𝟙 U.unit))) (e A).hom (e A').hom := by
  let R := (Bicategory.Prod.sectL M U.unit).toPseudofunctor.comp S.tensor
  have hR (a b : M) : (R.mapFunctor a b).IsEquivalence :=
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence.isEquivalence_mapFunctor
      (θ := U.rightUnitor.hom) (fun X => by
        obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := isEquivalence_app U.rightUnitor X
        exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl⟩) a b
  obtain ⟨r, ⟨m⟩⟩ := exists_equivalenceBetweenEnds R (𝟙 (R.comp R))
    (fun _ => Bicategory.isEquivalence_id _) (cancelLast U) fun A =>
      (isEquivalence_app S.associator ((A, U.unit), U.unit)).comp
        (SymBicatGeneral.isEquivalence_tensorHom S (Bicategory.isEquivalence_id A)
          (isEquivalence_app U.leftUnitor U.unit))
  let η : R.comp R ⟶ (Pseudofunctor.id M).comp R := Pseudofunctor.StrongTrans.postWhisker r.hom R
  let m' : η ≅ cancelLast U := (leftUnitor η).symm ≪≫ m
  refine ⟨r, fun A => (MonoidalBicategory.modIso m' A).symm, fun {A A'} f => ?_⟩
  have h : SquareComm (R.mapSquare (r.hom.naturality f)) ((cancelLast U).naturality f)
      (MonoidalBicategory.modIso m' A).hom (MonoidalBicategory.modIso m' A').hom :=
    m'.hom.as.naturality f
  rw [MonoidalHomomorphismData.core_sectL_mapSquare] at h
  have s₁ := legsComm_firstNat S f (Iso.refl (𝟙 U.unit)) (Iso.refl (𝟙 U.unit))
  have s₂ := legsComm_tensorNat S (legsComm_refl (idNat f)) (legsComm_lNat_id U.unit (U := U))
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₁ s₂
  exact SquareComm.of_legsComm_iso (Iso.refl _) (Iso.refl _) (s₁.pasteNat s₂) (LegsComm.refl _)
    (h.inv _ _)

end FurtherProofs.EmergentFermions
