/-
The double braiding of a half-braided module endofunctor with the unit.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Cells

/-!
# Double braidings with the unit

The unit passes a half-braided module endofunctor `P` by its unitors and back by the half-braiding
of `P`. The trivialisation of this half-braiding at the unit trivialises the double passage,
naturally in `P`.

* `FurtherProofs.EmergentFermions.exists_trivialPassage`: the trivialisation.
* `FurtherProofs.EmergentFermions.isUnitSquare_passage`: its naturality.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The cancellation of a passage that ends at an identity. -/
def passagePaste {o p q : Q} {l : o ⟶ p} {r' : p ⟶ q} {h : q ⟶ o} {r : q ⟶ p} (i : h ≫ l ≅ r)
    (ε : r' ≫ r ≅ 𝟙 p) : ((l ≫ r') ≫ h) ≫ l ≅ 𝟙 o ≫ l :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (l ≫ r') i ≪⊗≫ whiskerLeftIso l ε ≪⊗≫ Iso.refl _

/-- The cancellation of trivialised 1-morphisms is trivialised. -/
theorem core_isTriv_passagePaste {o : Q} {l r' h r : o ⟶ o} {i : h ≫ l ≅ r} {ε : r' ≫ r ≅ 𝟙 o}
    {tl : l ≅ 𝟙 o} {tr' : r' ≅ 𝟙 o} {th : h ≅ 𝟙 o} {tr : r ≅ 𝟙 o}
    (hi : IsTriv i.hom (trivComp th tl) tr) (hε : IsTriv ε.hom (trivComp tr' tr) (Iso.refl _)) :
    IsTriv (passagePaste i ε).hom (trivComp (trivComp (trivComp tl tr') th) tl)
      (trivComp (Iso.refl _) tl) := by
  simp only [passagePaste, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
    Category.id_comp, Category.comp_id]
  repeat' first
    | exact hi
    | exact hε
    | with_reducible apply IsTriv.whiskerLeft
    | with_reducible apply IsTriv.whiskerRight
    | with_reducible apply IsTriv.comp
    | exact IsTriv.associator_hom
    | exact IsTriv.associator_inv
    | exact IsTriv.leftUnitor_hom
    | exact IsTriv.rightUnitor_hom
    | exact IsTriv.leftUnitor_inv
    | exact IsTriv.rightUnitor_inv
    | exact IsTriv.id

/-- A 2-morphism is trivialised when it is after whiskering with a trivialised 1-morphism. -/
theorem core_isTriv_of_whiskerRight {o : Q} {f g l : o ⟶ o} {η : f ⟶ g} {tf : f ≅ 𝟙 o}
    {tg : g ≅ 𝟙 o} {tl : l ≅ 𝟙 o} (h : IsTriv (η ▷ l) (trivComp tf tl) (trivComp tg tl)) :
    IsTriv η tf tg := by
  refine core_whiskerRight_injective tl ?_
  unfold IsTriv at h
  simpa only [Iso.trans_hom, whiskerRightIso_hom, ← comp_whiskerRight_assoc, cancel_mono] using h

/-- A square read along its sides is a unit square along the readings. -/
theorem core_isUnitSquare_unconj {a b : Q} {u u' w w' : a ⟶ b} {t : a ⟶ a} {t' : b ⟶ b}
    {n : u ≫ t' ≅ t ≫ w} {i : u ≅ u'} {j : w ≅ w'} {κ : u' ⟶ w'} {e : t ≅ 𝟙 a} {e' : t' ≅ 𝟙 b}
    (h : IsUnitSquare (whiskerRightIso i.symm t' ≪≫ n ≪≫ whiskerLeftIso t j).hom κ e e') :
    IsUnitSquare n.hom (i.hom ≫ κ ≫ j.inv) e e' := by
  unfold IsUnitSquare at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc,
    whisker_exchange_assoc, leftUnitor_naturality] at h
  have h' := congrArg (fun η ↦ i.hom ▷ t' ≫ η ≫ j.inv) h
  simpa [← whisker_exchange_assoc] using h'

/-- Readings that cancel. -/
theorem core_cancelReadings {a b : Q} {f g g' : a ⟶ b} (i : f ≅ g) (j : g' ≅ g) :
    (i.hom ≫ j.inv) ≫ j.hom ≫ 𝟙 g ≫ i.inv = 𝟙 f := by
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- **The double braiding with the unit is trivialised** coherently. -/
theorem exists_trivialPassage {P : LinearModuleEnd k A}
    (h : TwoHalfBraiding (OppEnd.monoidal k A) P) :
    ∃ (t : (unitBraid (OppEnd.monoidal k A)).app P ≫ h.app (OppEnd.monoidal k A).tensorUnit.unit ≅
        𝟙 ((OppEnd.monoidal k A).tensorObj (OppEnd.monoidal k A).tensorUnit.unit P))
      (e : ∀ m : M, (h.app (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅
        𝟙 (P.1.obj m)), (∀ m, TrivialAt k A h.squares h.monoidality m (e m)) ∧
      ∀ m, IsTriv (Q := M) (cellApp k A t.hom m) (trivComp (Q := M) (readUnitBraid k A P m) (e m))
        (Iso.refl (𝟙 (P.1.obj m))) := by
  let U := OppEnd.monoidal k A
  obtain ⟨i, hi⟩ := exists_unitTrivialisation h
  let η := MonoidalBicategory.modIso U.tensorUnit.leftUnitor.unit P
  let t := (whiskerRightIsoEquiv (f := U.tensorUnit.lApp P) η (U.lInvHomId P)
    ((unitBraid U).app P ≫ h.app U.tensorUnit.unit) (𝟙 _)).symm (passagePaste i (U.rInvHomId P))
  have ht : whiskerRightIso t (U.tensorUnit.lApp P) = passagePaste i (U.rInvHomId P) :=
    (whiskerRightIsoEquiv (f := U.tensorUnit.lApp P) η (U.lInvHomId P) _ _).apply_symm_apply _
  refine ⟨t, readUnitAt k A i, trivialAt_readUnitAt k A hi, fun m ↦ ?_⟩
  refine core_isTriv_of_whiskerRight (Q := M) (tl := Iso.refl (𝟙 (P.1.obj m))) ?_
  have h₀ := core_isTriv_passagePaste (Q := M) (i := cellIso k A i m)
    (ε := cellIso k A (U.rInvHomId P) m) (core_isTriv_counitOfDef (Q := M) (cellIso k A i m))
    (isTriv_rInvHomId k A P m)
  exact (congrArg (fun e ↦ cellApp k A (Iso.hom e) m ≫ _) ht).trans h₀

variable {P P' : LinearModuleEnd k A} {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P}
  {h' : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P'}
  {n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h}
  {n' : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h'}
  {R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y}
  {R' : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h' X Y}

/-- **Trivialised double braidings with the unit are natural** in 1-morphisms of half-braided
objects. -/
theorem isUnitSquare_passage {f : P ⟶ P'}
    {γ : CellOver (OppEnd.monoidal k A).toTensorAssociator h h' f} (hn : CellNatural n n' γ)
    (hm : CellMonoidal R R' γ)
    {e : ∀ m : M, (h (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (P.1.obj m)}
    {e' : ∀ m : M, (h' (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (P'.1.obj m)}
    (he : ∀ m, TrivialAt k A n R m (e m)) (he' : ∀ m, TrivialAt k A n' R' m (e' m))
    {t : (unitBraid (OppEnd.monoidal k A)).app P ≫ h (OppEnd.monoidal k A).tensorUnit.unit ≅
      𝟙 ((OppEnd.monoidal k A).tensorObj (OppEnd.monoidal k A).tensorUnit.unit P)}
    {t' : (unitBraid (OppEnd.monoidal k A)).app P' ≫ h' (OppEnd.monoidal k A).tensorUnit.unit ≅
      𝟙 ((OppEnd.monoidal k A).tensorObj (OppEnd.monoidal k A).tensorUnit.unit P')}
    (ht : ∀ m, IsTriv (Q := M) (cellApp k A t.hom m)
      (trivComp (Q := M) (readUnitBraid k A P m) (e m)) (Iso.refl (𝟙 (P.1.obj m))))
    (ht' : ∀ m, IsTriv (Q := M) (cellApp k A t'.hom m)
      (trivComp (Q := M) (readUnitBraid k A P' m) (e' m)) (Iso.refl (𝟙 (P'.1.obj m)))) :
    IsUnitSquare (CategoryTheory.Bicategory.pasteNat
      ((unitBraid (OppEnd.monoidal k A)).naturality f)
      (γ (OppEnd.monoidal k A).tensorUnit.unit)).hom (𝟙 _) t t' := by
  let U := OppEnd.monoidal k A
  let I := U.tensorUnit.unit
  refine InducedBicategory.hom₂_ext (Subtype.ext
    (Pseudofunctor.StrongTrans.homCategory.ext fun m ↦ ?_))
  have h₁ := IsUnitSquare.paste (Q := M) (n := cellIso k A ((unitBraid U).naturality f) m)
    (n₂ := cellIso k A (γ I) m) (isUnitSquare_unitBraid k A f m)
    (core_isUnitSquare_unconj (Q := M) (i := readRight k A f I m) (j := readLeft k A I f m)
      (isUnitSquare_cellSquare_unit k A hn hm (he m) (he' m)))
  exact h₁.congr (e₁ := cellIso k A t m) (e₁' := cellIso k A t' m)
    (core_cancelReadings (Q := M) (readLeft k A I f m) (readRight k A f I m))
    ((Category.comp_id _).symm.trans (ht m)).symm ((Category.comp_id _).symm.trans (ht' m)).symm

end FurtherProofs.EmergentFermions

end
