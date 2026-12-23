/-
The double half-braiding with the unit of a half-braided module endofunctor.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CentreUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.DoubleBraiding
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitBraided
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Passage

/-!
# The return past the unit

A half-braided module endofunctor `P` passes the unit by its half-braiding, and the unit passes `P`
back by its unitors. The trivialisation of the half-braiding at the unit trivialises this return,
naturally in `P`.

* `FurtherProofs.EmergentFermions.IsTrivialReturn`: the trivialisation.
* `FurtherProofs.EmergentFermions.exists_isTrivialReturn`: its existence.
* `FurtherProofs.EmergentFermions.IsTrivialReturn.squareComm`: its naturality.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b : Q}

/-- Readings that cancel in the other order. -/
theorem core_cancelReadings' {f g g' : a ⟶ b} (i : f ≅ g) (j : g' ≅ g) :
    (i.hom ≫ 𝟙 g ≫ j.inv) ≫ j.hom ≫ i.inv = 𝟙 f := by
  simp

/-- Trivialisations of which a square is the identity square commute with it. -/
theorem core_squareComm_of_isUnitSquare {u : a ⟶ b} {t : a ⟶ a} {t' : b ⟶ b} {n : u ≫ t' ≅ t ≫ u}
    {e : t ≅ 𝟙 a} {e' : t' ≅ 𝟙 b} (h : IsUnitSquare n.hom (𝟙 u) e e') :
    SquareComm n (idNat u) e.hom e'.hom := by
  simpa only [SquareComm, idNat, Iso.refl_symm, Iso.trans_refl, Iso.trans_hom, Iso.symm_hom] using
    h.natural (IsUnitSquare.refl u)

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {P : LinearModuleEnd k A}

/-- A trivialisation of the return past the unit that is, at every object, that of the
half-braiding at the unit. -/
def IsTrivialReturn (h : TwoHalfBraiding (OppEnd.monoidal k A) P)
    (t : h.app (OppEnd.monoidal k A).tensorUnit.unit ≫ (unitBraid (OppEnd.monoidal k A)).app P ≅
      𝟙 ((OppEnd.monoidal k A).tensorObj P (OppEnd.monoidal k A).tensorUnit.unit)) : Prop :=
  ∃ e : ∀ m : M, (h.app (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (P.1.obj m),
    ∀ m, TrivialAt k A h.squares h.monoidality m (e m) ∧
      IsTriv (Q := M) (cellApp k A t.hom m) (trivComp (Q := M) (e m) (readUnitBraid k A P m))
        (Iso.refl (𝟙 (P.1.obj m)))

/-- **The return past the unit is trivialised** coherently. -/
theorem exists_isTrivialReturn (h : TwoHalfBraiding (OppEnd.monoidal k A) P) :
    ∃ t, IsTrivialReturn h t := by
  let U := OppEnd.monoidal k A
  obtain ⟨i, hi⟩ := exists_unitTrivialisation h
  refine ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso i (U.rInv P) ≪≫ U.rHomInvId P, readUnitAt k A i,
    fun m ↦ ⟨trivialAt_readUnitAt k A hi m, ?_⟩⟩
  have hi' : IsTriv (Q := M) (cellIso k A i m).hom
      (trivComp (Q := M) (readUnitAt k A i m) (Iso.refl (𝟙 (P.1.obj m))))
      (Iso.refl (𝟙 (P.1.obj m))) := core_isTriv_counitOfDef (Q := M) (cellIso k A i m)
  have hr : IsTriv (Q := M) (cellIso k A (U.rHomInvId P) m).hom
      (trivComp (Q := M) (Iso.refl (𝟙 (P.1.obj m))) (readUnitInv k A P m))
      (Iso.refl (𝟙 (P.1.obj m))) :=
    IsTriv.inv (η := (cellIso k A (U.rHomInvId P) m).symm) (isTriv_rHomInvId k A P m)
  exact IsTriv.comp (Q := M) IsTriv.associator_inv (hi'.whiskerRight.comp hr)

/-- **Trivialised returns past the unit are natural** in 1-morphisms of half-braided objects. -/
theorem IsTrivialReturn.squareComm {X X' : HalfBraided (OppEnd.monoidal k A)} (f : X ⟶ X') {t t'}
    (ht : IsTrivialReturn X.braiding t) (ht' : IsTrivialReturn X'.braiding t') :
    SquareComm (doubleSquare f (unitBraided (centreUnitOppEnd k A))) (idNat _) t.hom t'.hom := by
  let U := OppEnd.monoidal k A
  let I := U.tensorUnit.unit
  let φ := TwoHalfBraiding.Hom.hom f
  let γ := TwoHalfBraiding.Hom.cell f
  obtain ⟨e, he⟩ := ht
  obtain ⟨e', he'⟩ := ht'
  have h : IsUnitSquare (CategoryTheory.Bicategory.pasteNat (γ I) ((unitBraid U).naturality φ)).hom
      (𝟙 _) t t' := by
    refine InducedBicategory.hom₂_ext (Subtype.ext
      (Pseudofunctor.StrongTrans.homCategory.ext fun m ↦ ?_))
    have h₁ := IsUnitSquare.paste (Q := M) (n := cellIso k A (γ I) m)
      (n₂ := cellIso k A ((unitBraid U).naturality φ) m)
      (core_isUnitSquare_unconj (Q := M) (i := readRight k A φ I m) (j := readLeft k A I φ m)
        (isUnitSquare_cellSquare_unit k A (TwoHalfBraiding.Hom.natural f)
          (TwoHalfBraiding.Hom.monoidal f) (he m).1 (he' m).1))
      (isUnitSquare_unitBraid k A φ m)
    exact h₁.congr (e₁ := cellIso k A t m) (e₁' := cellIso k A t' m)
      (core_cancelReadings' (Q := M) (readRight k A φ I m) (readLeft k A I φ m))
      ((Category.comp_id _).symm.trans (he m).2).symm
      ((Category.comp_id _).symm.trans (he' m).2).symm
  exact core_squareComm_of_isUnitSquare h

end FurtherProofs.EmergentFermions

end
