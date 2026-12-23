/-
Products of trivialised returns past the unit.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Trivialised
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TrivialisedRetract
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Composite
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Factors
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Return

/-!
# Products of returns past the unit

A half-braided module endofunctor passes two copies of the unit and they pass it back. The product
of the trivialisations of these returns is the trivialisation at one copy, along the left unitor.

* `FurtherProofs.EmergentFermions.IsTrivialReturn.multiply`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o : Q}

/-- An endomorphism is trivialised if it is so between cancelling trivialised 1-morphisms. -/
theorem core_isTriv_of_tensorCell {A A' b b' : o ⟶ o} {tA : A ≅ 𝟙 o} {tA' : A' ≅ 𝟙 o} {tb : b ≅ 𝟙 o}
    {tb' : b' ≅ 𝟙 o} {T : b ≫ b' ≅ 𝟙 o} {u : 𝟙 o ≅ A ≫ A'}
    (hu : IsTriv u.hom (Iso.refl _) (trivComp tA tA'))
    (h : IsTriv (𝟙 (A ≫ (b ≫ b') ≫ A') ⊗≫ A ◁ (T.hom ▷ A') ⊗≫ u.inv ⊗≫ 𝟙 (𝟙 o))
      (trivComp tA (trivComp (trivComp tb tb') tA')) (Iso.refl _)) :
    IsTriv T.hom (trivComp tb tb') (Iso.refl _) := by
  have h₀ : IsTriv (trivComp tb tb').hom (trivComp tb tb') (Iso.refl _) := Category.comp_id _
  have e := h.eq (core_isTriv_tensorCell h₀ hu)
  simp only [bicategoricalComp, cancel_epi, cancel_mono] at e
  have e' : T.hom = (trivComp tb tb').hom :=
    core_whisker_injective tA tA' (by simpa using congrArg ((α_ _ _ _).hom ≫ · ≫ (α_ _ _ _).inv) e)
  rwa [e']

/-- A 2-morphism that reads as coherence along a trivialised splitting is trivialised. -/
theorem core_isTriv_of_readsSplit {H F f G g a a' c : o ⟶ o} {η : a ≫ H ≫ a' ⟶ F ≫ c ≫ G}
    {S : H ≅ f ≫ g} {i : a ≅ 𝟙 o} {i' : a' ≅ 𝟙 o} {j : c ≅ 𝟙 o} {eF : F ≅ f} {eG : G ≅ g}
    {d : H ≅ 𝟙 o} {e : f ≅ 𝟙 o} {e' : g ≅ 𝟙 o}
    (h : Reads η (readComp i (readComp S i')) (readComp eF (readComp j eG)) (passTensorCell f g))
    (hS : IsTriv S.hom d (trivComp e e')) :
    IsTriv η (trivComp i (trivComp d i')) (trivComp (eF ≪≫ e) (trivComp j (eG ≪≫ e'))) := by
  have h₀ := core_isTriv_of_reads h (IsTriv.leftUnitor_hom.comp (IsTriv.rightUnitor_hom.comp
    (IsTriv.whiskerLeft (eh := e) (IsTriv.leftUnitor_inv (ef := e')))))
  rw [core_trivComp_trans, core_trivComp_trans, core_trivComp_trans, core_trivComp_trans,
    show S ≪≫ trivComp e e' = d from Iso.ext hS] at h₀
  simpa only [Iso.trans_refl] using h₀

/-- A trivialised second factor is dropped. -/
theorem core_isTriv_dropSecond {f g : o ⟶ o} (e : f ≅ 𝟙 o) (t : g ≅ 𝟙 o) :
    IsTriv (dropSecond f t).hom (trivComp e t) e :=
  (IsTriv.whiskerLeft (show IsTriv t.hom t (Iso.refl _) from Category.comp_id _)).comp
    IsTriv.rightUnitor_hom

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  (P : LinearModuleEnd k A) (m : M)

/-- The trivialisation of two copies of the unit that pass an endofunctor. -/
def readUnitPair : (tensorFamily (unitHalfBraiding k A).app (unitHalfBraiding k A).app
      P).hom.trans.app m ≅ 𝟙 (P.1.obj m) :=
  readTensorFamily k A (unitHalfBraiding k A).app (unitHalfBraiding k A).app P m ≪≫
    trivComp (Q := M) (trivMap (OppEnd.monoidal k A).tensorUnit.unit.1.toPseudofunctor
      (readUnitBraid k A P m)) (readUnitBraid k A P m)

/-- The cell over the left unitor of the unit is trivialised. -/
theorem isTriv_leftUnitorCell_unit :
    IsTriv (Q := M) (cellApp k A (leftUnitorCell (OppEnd.monoidal k A)
        (unitHalfBraiding k A).app P).hom m)
      (trivComp (Q := M) (readRight k A ((OppEnd.monoidal k A).tensorUnit.lApp
        (OppEnd.monoidal k A).tensorUnit.unit) P m) (readUnitBraid k A P m))
      (trivComp (Q := M) (readUnitPair k A P m)
        (readLeft k A P ((OppEnd.monoidal k A).tensorUnit.lApp
          (OppEnd.monoidal k A).tensorUnit.unit) m ≪≫
            trivMap P.1.toPseudofunctor (Iso.refl (𝟙 m)))) := by
  let U := OppEnd.monoidal k A
  let I := U.tensorUnit.unit
  let u := (unitHalfBraiding k A).app
  let b := readUnitBraid k A P m
  have hb : IsTriv (Q := M) (readUnitFamilyLeft k A u P m).hom (readUnitPair k A P m) b :=
    IsTriv.comp (Q := M) rfl (core_isTriv_congr (Q := M) (core_isTriv_dropSecond (Q := M) b b)
      (congrArg (trivComp (Q := M) · b) (Iso.trans_refl b).symm) rfl)
  have h₀ := core_isTriv_of_isUnitSquare (Q := M) (isUnitSquare_leftUnitorCell k A u P m) hb
  have h₁ := core_isTriv_unconj (Q := M) (n := cellIso k A (leftUnitorCell U u P) m)
    (readRight k A (U.tensorUnit.lApp I) P m) (readLeft k A P (U.tensorUnit.lApp I) m)
    (IsTriv.inv (η := (cellSquare k A (leftUnitorCell U u) P m).symm) h₀)
  exact core_isTriv_congr (Q := M) h₁ (congrArg (trivComp (Q := M) · b) (Iso.trans_refl _)) rfl

/-- Two copies of the unit that pass an endofunctor, split by their hexagonator. -/
theorem isTriv_hexagonCell_unit :
    IsTriv (Q := M) (cellApp k A (hexagonCell (unitHalfBraiding k A).app
        (unitHalfBraiding k A).app P).hom m)
      (trivComp (Q := M) (readAssocInv k A (OppEnd.monoidal k A).tensorUnit.unit
          (OppEnd.monoidal k A).tensorUnit.unit P m)
        (trivComp (Q := M) (readUnitPair k A P m) (readAssocInv k A P
          (OppEnd.monoidal k A).tensorUnit.unit (OppEnd.monoidal k A).tensorUnit.unit m)))
      (trivComp (Q := M) (readLeft k A (OppEnd.monoidal k A).tensorUnit.unit
          ((unitHalfBraiding k A).app P) m ≪≫
          trivMap (OppEnd.monoidal k A).tensorUnit.unit.1.toPseudofunctor (readUnitBraid k A P m))
        (trivComp (Q := M) (readAssocInv k A (OppEnd.monoidal k A).tensorUnit.unit P
            (OppEnd.monoidal k A).tensorUnit.unit m)
          (readRight k A ((unitHalfBraiding k A).app P)
            (OppEnd.monoidal k A).tensorUnit.unit m ≪≫ readUnitBraid k A P m))) := by
  let I := (OppEnd.monoidal k A).tensorUnit.unit
  let b := readUnitBraid k A P m
  have h := core_isTriv_of_reads (Q := M) (reads_hexagonCell (unitHalfBraiding k A).app
    (unitHalfBraiding k A).app P m b b)
    (core_isTriv_middleUnit (Q := M) (tf₁ := I.1.mapId (P.1.obj m)) (tf₂ := Iso.refl _))
  exact core_isTriv_congr (Q := M) h (core_readBetween (Q := M) _ _ _ _ _ _)
    (core_readAround (Q := M) _ _ _ _ _)

variable {k A P m}

/-- **Two copies of the unit that return past a half-braided endofunctor**, trivialised one after
the other, are trivialised by its half-braiding at both. -/
theorem isTriv_of_factorsCell_unit {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P}
    {R : MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h
      (OppEnd.monoidal k A).tensorUnit.unit (OppEnd.monoidal k A).tensorUnit.unit}
    {e : (h (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (P.1.obj m)}
    {d : (h ((OppEnd.monoidal k A).tensorObj (OppEnd.monoidal k A).tensorUnit.unit
      (OppEnd.monoidal k A).tensorUnit.unit)).hom.trans.app m ≅ 𝟙 (P.1.obj m)}
    (hR : IsTriv (Q := M) (splitIso k A R m).hom d (trivComp (Q := M) e
      (trivMap (OppEnd.monoidal k A).tensorUnit.unit.1.toPseudofunctor e)))
    {t : h (OppEnd.monoidal k A).tensorUnit.unit ≫ (unitHalfBraiding k A).app P ≅ 𝟙 _}
    (ht : IsTriv (Q := M) (cellApp k A t.hom m) (trivComp (Q := M) e (readUnitBraid k A P m))
      (Iso.refl (𝟙 (P.1.obj m))))
    {T : h ((OppEnd.monoidal k A).tensorObj (OppEnd.monoidal k A).tensorUnit.unit
        (OppEnd.monoidal k A).tensorUnit.unit) ≫ tensorFamily (unitHalfBraiding k A).app
          (unitHalfBraiding k A).app P ≅ 𝟙 _}
    (hT : Descent.tensorCell (OppEnd.monoidal k A).toTensorAssociator P
        (OppEnd.monoidal k A).tensorUnit.unit (OppEnd.monoidal k A).tensorUnit.unit T =
      Descent.factorsCell R (hexagonCell (unitHalfBraiding k A).app
        (unitHalfBraiding k A).app P) t t) :
    IsTriv (Q := M) (cellApp k A T.hom m) (trivComp (Q := M) d (readUnitPair k A P m))
      (Iso.refl (𝟙 (P.1.obj m))) := by
  let U := OppEnd.monoidal k A
  let I := U.tensorUnit.unit
  let u := (unitHalfBraiding k A).app
  have h₁ := core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
    (reads_leftComp k A I (h I) (u P) m)
    (IsTriv.mapComp_hom (Q := M) (P := M) I.1.toPseudofunctor (ex := e)
      (ey := readUnitBraid k A P m))) rfl (core_trivComp_trans (Q := M) _ _ _ _)
  have h₂ := core_isTriv_of_reads (Q := M) (reads_leftMap₂ k A t.hom I m)
    (core_isTriv_congr (Q := M) (IsTriv.map₂ (Q := M) (P := M) I.1.toPseudofunctor ht) rfl
      (core_trivMap_refl (Q := M) I.1.toPseudofunctor _))
  have h₃ : IsTriv (Q := M) (cellIso k A (U.tensorIdIso I (U.tensorObj P I)) m).hom
      (readLeft k A I (𝟙 (U.tensorObj P I)) m ≪≫ I.1.mapId _) (Iso.refl _) :=
    (congrArg (· ≫ _) (OppEnd.cellApp_tensorIdIso k A I (U.tensorObj P I) m)).trans
      (Category.comp_id _)
  have h₄ := core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
    (reads_rightComp k A (h I) (u P) I m) (IsTriv.id (Q := M)
      (ef := trivComp (Q := M) e (readUnitBraid k A P m)))) rfl
    (core_trivComp_trans (Q := M) _ _ _ _)
  have h₅ := core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
    (reads_rightMap₂ k A t.hom I m) ht) rfl (Iso.trans_refl _)
  have h₆ : IsTriv (Q := M) (cellIso k A (U.tensorIdIso (U.tensorObj P I) I) m).hom
      (readRight k A (𝟙 (U.tensorObj P I)) I m) (Iso.refl _) :=
    ((congrArg (· ≫ _) (OppEnd.cellApp_tensorIdIso k A (U.tensorObj P I) I m)).trans
      (core_readUnitRight (Q := M) ((U.tensorObj P I).1.mapId m))).trans (Category.comp_id _)
  have key := core_isTriv_factorsCell (Q := M) (u₁ := cellIso k A (U.assocUnitIso I I P) m)
    (R := cellIso k A R m) (S := cellIso k A (hexagonCell u u P) m)
    (lc := cellIso k A (leftComp (S := U.toTensorAssociator) I (h I) (u P)) m)
    (li := cellIso k A (U.tensorIdIso I (U.tensorObj P I)) m)
    (u₂ := cellIso k A (U.assocUnitIso I P I) m)
    (rc := cellIso k A (rightComp (S := U.toTensorAssociator) (h I) (u P) I) m)
    (ri := cellIso k A (U.tensorIdIso (U.tensorObj P I) I) m)
    (isTriv_assocUnitIso k A m I I P)
    (core_isTriv_of_readsSplit (Q := M) (reads_splitIso k A R m) hR)
    (isTriv_hexagonCell_unit k A P m) h₁ h₂ h₃ (isTriv_assocUnitIso k A m I P I) h₄ h₅ h₆
  exact core_isTriv_of_tensorCell (Q := M) (T := cellIso k A T m)
    (u := cellIso k A (U.assocUnitIso P I I) m) (isTriv_assocUnitIso k A m P I I)
    ((congrArg (fun η ↦ cellApp k A η m ≫ _) hT).trans key)

/-- **The trivialised return past the unit is its own square**, along the left unitor. -/
theorem IsTrivialReturn.multiply {X : HalfBraided (OppEnd.monoidal k A)} {t}
    (ht : IsTrivialReturn X.braiding t) :
    Multiply (X := X) (Y := unitBraided (centreUnitOppEnd k A))
      (Y' := unitBraided (centreUnitOppEnd k A)) (W := unitBraided (centreUnitOppEnd k A))
      ((centreUnitOppEnd k A).left (centreUnitOppEnd k A).braiding X.obj) t t t := by
  let U := OppEnd.monoidal k A
  let I := U.tensorUnit.unit
  let P := X.obj
  obtain ⟨T, hT⟩ := exists_tensorCell_eq_factorsCell (X.braiding.monoidality I I)
    (hexagonCell (unitHalfBraiding k A).app (unitHalfBraiding k A).app P) t t
  refine ⟨T, eq_of_cellApp fun m ↦ ?_, hT⟩
  obtain ⟨e, he⟩ := ht
  obtain ⟨⟨d, hd, hS⟩, ht⟩ := he m
  have hn := core_isTriv_congr (Q := M) (core_isTriv_unconj (Q := M)
    (n := cellIso k A (X.braiding.squares (U.tensorUnit.lApp I)) m)
    (readLeft k A P (U.tensorUnit.lApp I) m) (readRight k A (U.tensorUnit.lApp I) P m) hd) rfl
      (congrArg (trivComp (Q := M) d) (Iso.trans_refl _))
  have hp := core_isTriv_pasteNat (Q := M)
    (m := cellIso k A (leftUnitorCell U (unitHalfBraiding k A).app P) m) hn
    (isTriv_leftUnitorCell_unit k A P m)
  exact IsTriv.eq (Q := M) ((IsTriv.whiskerLeft ht).comp
    (IsTriv.rightUnitor_hom.comp IsTriv.leftUnitor_inv))
    (hp.comp (isTriv_of_factorsCell_unit hS ht hT).whiskerRight)

end FurtherProofs.EmergentFermions

end
