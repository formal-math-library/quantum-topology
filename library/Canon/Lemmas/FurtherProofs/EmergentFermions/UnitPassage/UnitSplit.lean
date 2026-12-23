/-
Half-braidings of module endofunctors at tensor products with the unit.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquareSplit
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Across

/-!
# Half-braidings at tensor products with the unit

Let `h` be a half-braiding of a module endofunctor, trivialised at the unit `I`. Its monoidality
cells split `h` at `I ⊗ Z` and at `Z ⊗ I` into `h` at `Z` and a trivialised factor. These splittings
are the comparisons that the unitors of `Z` give by naturality.

* `FurtherProofs.EmergentFermions.isUnitSquare_natSquare_lApp`: the left unitor.
* `FurtherProofs.EmergentFermions.isUnitSquare_natSquare_rApp`: the right unitor.
* `FurtherProofs.EmergentFermions.isUnitSquare_natSquare_unitBraid`: the braid of the unit.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a : LinearModuleEnd k A} (h : TwoHalfBraiding (OppEnd.monoidal k A) a)

/-- **The half-braiding at `I ⊗ Z`** splits into that at `Z` and a trivialised factor. -/
theorem isUnitSquare_natSquare_lApp (Z : LinearModuleEnd k A) (m : M)
    {e : (h.app (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app (Z.1.obj m) ≅
      𝟙 (a.1.obj (Z.1.obj m))}
    (he : TrivialAt k A h.squares h.monoidality (Z.1.obj m) e) :
    IsUnitSquare (Q := M)
      (natSquare k A h.squares ((OppEnd.monoidal k A).tensorUnit.lApp Z) m).inv
      (splitIso k A (h.monoidality (OppEnd.monoidal k A).tensorUnit.unit Z) m ≪≫
        dropFirst (Q := M) e ((h.app Z).hom.trans.app m)).hom
      (trivMap a.1.toPseudofunctor (Iso.refl (𝟙 (Z.1.obj m))))
      (Iso.refl (𝟙 (Z.1.obj (a.1.obj m)))) := by
  let U := OppEnd.monoidal k A
  let I := U.tensorUnit.unit
  let lI := U.tensorUnit.lApp I
  let lZ := U.tensorUnit.lApp Z
  obtain ⟨d, hd, hS⟩ := he
  let tP := trivMap a.1.toPseudofunctor (Iso.refl (𝟙 (Z.1.obj m)))
  let tm := Iso.refl (𝟙 (Z.1.obj (a.1.obj m)))
  let κ := acrossIso (Q := M) (natSquare k A h.squares lZ m) tP tm
  let κx := acrossIso (Q := M) (natSquare k A h.squares lI (Z.1.obj m)) tP
    (Iso.refl (𝟙 (a.1.obj (Z.1.obj m))))
  let κ₁ := acrossIso (Q := M) (rightSquare k A h.squares lI Z m) tP tm
  let κ₂ := acrossIso (Q := M) (leftSquare k A h.squares I lZ m) tP tm
  have hR := rightSquare_split k A h lI Z m
  have hL := leftSquare_split k A h I lZ m
  have hc := (cocycle_iff k A h.squares h.monoidality I I Z).1 (h.cocycle I I Z) m
  have h₁ : κ₁.hom ≫ (splitIso k A (h.monoidality I Z) m).hom =
      (splitIso k A (h.monoidality (U.tensorObj I I) Z) m).hom ≫ κx.hom ▷ _ := by
    have h₀ := core_acrossComm (Q := M) (e := tP) (e' := tm) hR (isUnitSquare_acrossIso (Q := M))
      (core_isUnitSquare_pasteNat (Q := M)
        (T := (lI.hom.trans.naturality ((h.app Z).hom.trans.app m)).symm)
        (isUnitSquare_acrossIso (Q := M) (e := tP) (e' := Iso.refl (𝟙 (a.1.obj (Z.1.obj m)))))
        (IsUnitSquare.refl (Q := M) ((h.app Z).hom.trans.app m)))
    refine h₀.trans (congrArg (_ ≫ ·) ?_)
    exact (congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)
  have h₂ : κ₂.hom ≫ (splitIso k A (h.monoidality I Z) m).hom =
      (splitIso k A (h.monoidality I (U.tensorObj I Z)) m).hom ≫
        ((h.app I).hom.trans.app (Z.1.obj m) ◁ κ.hom : _) := by
    have hI : I.1.toPseudofunctor.mapSquare (natSquare k A h.squares lZ m) =
        natSquare k A h.squares lZ m := Iso.ext ((Category.id_comp _).trans (Category.comp_id _))
    have hN : IsUnitSquare (Q := M)
        ((h.app I).hom.trans.naturality (lZ.hom.trans.app m)).inv (𝟙 _) tP tP :=
      (core_isUnitSquare_naturality (P := M) (h.app I).hom.trans
        (Iso.refl (𝟙 (Z.1.obj m)))).congr rfl
          (congrArg (· ≫ (a.1.mapId _).hom) (congrArg a.1.map₂ (Category.id_comp _)))
          (Category.comp_id _)
    have h₀ := core_acrossComm (Q := M) (e := tP) (e' := tm) hL (isUnitSquare_acrossIso (Q := M))
      (core_isUnitSquare_pasteNat (Q := M) (T := I.1.toPseudofunctor.mapSquare
        (natSquare k A h.squares lZ m)) hN ((isUnitSquare_acrossIso (Q := M) (e := tP)
          (e' := tm)).of_eq (congrArg Iso.inv hI) rfl))
    refine h₀.trans (congrArg (_ ≫ ·) ?_)
    exact (congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans (Category.id_comp _)
  have h₃ : (regroupIso k A h.squares I I Z m).hom ≫ κ₁.hom = κ₂.hom := by
    let lIZ := U.tensorUnit.lApp (U.tensorObj I Z)
    let κ₃ := acrossIso (Q := M) (natSquare k A h.squares lIZ m) tP tm
    have hA : IsUnitSquare (Q := M) (natSquare k A h.squares (U.assocApp I I Z) m).inv
        (regroupIso k A h.squares I I Z m).inv
        (trivMap a.1.toPseudofunctor (readAssoc k A I I Z m)) tm :=
      core_isUnitSquare_of_legsComm (Q := M) (f := Iso.refl _) (f' := Iso.refl _)
        (natSquare_assoc k A h.squares I I Z m)
        (Category.comp_id _) (Category.comp_id _) (core_isUnitSquare_isoSquare (Q := M) _)
    have hi : κ₁.hom = (regroupIso k A h.squares I I Z m).inv ≫ κ₃.hom := by
      have hl := ((core_legsConj (Q := M) (a.1.toPseudofunctor.map₂Iso (readRight k A lI Z m))
        (readRight k A lI Z (a.1.obj m)) (natSquare k A h.squares
          (U.tensorHom lI (𝟙 Z)) m)).inv (a.1.toPseudofunctor.map₂Iso (readRight k A lI Z m))
            (readRight k A lI Z (a.1.obj m))).comp
        ((natSquare_map₂ k A h (U.twoUnitors.lambda I Z).hom m).comp
          (natSquare_comp k A h (U.assocApp I I Z) lIZ m))
      refine core_isUnitSquare_unique (Q := M)
        (isUnitSquare_acrossIso (Q := M) (e := tP) (e' := tm))
        (core_isUnitSquare_of_legsComm (Q := M) hl ?_ ?_ (core_isUnitSquare_sqVPaste (Q := M) hA
          (isUnitSquare_acrossIso (Q := M) (e := tP) (e' := tm))))
      · exact (IsTriv.inv (Q := M) (η := a.1.toPseudofunctor.map₂Iso (readRight k A lI Z m))
          (IsTriv.map₂ (Q := M) a.1.toPseudofunctor (ey := Iso.refl (𝟙 (Z.1.obj m)))
            (Category.comp_id _))).comp ((IsTriv.map₂ (Q := M) a.1.toPseudofunctor
              (isTriv_lambda k A I Z m)).comp (IsTriv.mapComp_hom (Q := M) a.1.toPseudofunctor))
      · exact (IsTriv.inv (Q := M) (η := readRight k A lI Z (a.1.obj m)) (eg := tm)
          (Category.comp_id _)).comp ((isTriv_lambda k A I Z (a.1.obj m)).comp (IsTriv.id (Q := M)))
    have hii : κ₂.hom ≫ κ.hom = κ₃.hom ≫ κ.hom := by
      let r := readLeft k A I lZ
      have hN (m : M) : IsTriv (Q := M) (cellApp k A (U.tensorUnit.lNat lZ).hom m)
          (trivComp (Q := M) (r m) (Iso.refl (𝟙 (Z.1.obj m))))
          (trivComp (Q := M) (Iso.refl (𝟙 (Z.1.obj m))) (Iso.refl (𝟙 (Z.1.obj m)))) :=
        core_isTriv_of_isUnitSquare (Q := M) (cellApp_lNat k A lZ m) (Category.comp_id _)
      have h₄ : IsUnitSquare (Q := M)
          (natSquare k A h.squares (U.tensorHom (𝟙 I) lZ) m).inv κ₂.hom
          (trivMap a.1.toPseudofunctor (r m)) (r (a.1.obj m)) :=
        core_isUnitSquare_of_legsComm (Q := M) (f' := tm) (core_legsConj (Q := M)
          (a.1.toPseudofunctor.map₂Iso (r m)) (r (a.1.obj m)) _)
          (IsTriv.map₂ (Q := M) a.1.toPseudofunctor (ex := r m) (ey := Iso.refl (𝟙 (Z.1.obj m)))
            (Category.comp_id _)) (Category.comp_id _)
          (isUnitSquare_acrossIso (Q := M) (e := tP) (e' := tm))
      have h₅ := core_isUnitSquare_of_legsComm (Q := M)
        (e := trivMap a.1.toPseudofunctor (trivComp (r m) (Iso.refl (𝟙 (Z.1.obj m)))))
        (e' := trivComp (r (a.1.obj m)) tm)
        (natSquare_comp k A h (U.tensorHom (𝟙 I) lZ) lZ m)
        (IsTriv.mapComp_hom (Q := M) a.1.toPseudofunctor) (IsTriv.id (Q := M))
        (core_isUnitSquare_sqVPaste (Q := M) h₄
          (isUnitSquare_acrossIso (Q := M) (e := tP) (e' := tm)))
      have h₆ := core_isUnitSquare_of_legsComm (Q := M)
        (e := trivMap a.1.toPseudofunctor (trivComp (r m) (Iso.refl (𝟙 (Z.1.obj m)))))
        (e' := trivComp (r (a.1.obj m)) tm)
        ((natSquare_map₂ k A h (U.tensorUnit.lNat lZ).hom m).comp (natSquare_comp k A h lIZ lZ m))
        ((IsTriv.map₂ (Q := M) a.1.toPseudofunctor (hN m)).comp
          (IsTriv.mapComp_hom (Q := M) a.1.toPseudofunctor))
        ((hN (a.1.obj m)).comp (IsTriv.id (Q := M)))
        (core_isUnitSquare_sqVPaste (Q := M)
          (isUnitSquare_acrossIso (Q := M) (S := natSquare k A h.squares lIZ m) (e := tP)
            (e' := tm))
          (isUnitSquare_acrossIso (Q := M) (S := natSquare k A h.squares lZ m) (e := tP)
            (e' := tm)))
      exact core_isUnitSquare_unique (Q := M) h₅ h₆
    exact (congrArg (_ ≫ ·) hi).trans ((Iso.hom_inv_id_assoc _ _).trans
      ((Iso.cancel_iso_hom_right _ _ κ).1 hii).symm)
  have hκ : κ.hom = _ := core_splitTrivFirst (Q := M) (s := splitIso k A (h.monoidality I Z) m)
    (sx := splitIso k A (h.monoidality I I) (Z.1.obj m))
    (s₁ := splitIso k A (h.monoidality (U.tensorObj I I) Z) m)
    (s₂ := splitIso k A (h.monoidality I (U.tensorObj I Z)) m)
    (g := (regroupIso k A h.squares I I Z m).hom) (d := d) (e := e)
    (κx := κx.hom) (κ₁ := κ₁.hom) (κ₂ := κ₂.hom) ?_ h₁ h₂ h₃ ?_ ?_
  · exact (isUnitSquare_acrossIso (Q := M)).of_eq rfl hκ
  · exact hc.trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) (congrArg (_ ◁ ·) (Category.comp_id _))))
  · exact core_isTriv_across (Q := M) (o := a.1.obj (Z.1.obj m)) hd
      (isUnitSquare_acrossIso (Q := M))
  · exact core_isTriv_congr (Q := M) hS rfl (congrArg (trivComp e) (Iso.trans_refl e))

/-- **The half-braiding at `Z ⊗ I`** splits into that at `Z` and a trivialised factor. -/
theorem isUnitSquare_natSquare_rApp (Z : LinearModuleEnd k A) (m : M)
    {e : (h.app (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (a.1.obj m)}
    (he : TrivialAt k A h.squares h.monoidality m e) :
    IsUnitSquare (Q := M)
      (natSquare k A h.squares ((OppEnd.monoidal k A).tensorUnit.rApp Z) m).inv
      (splitIso k A (h.monoidality Z (OppEnd.monoidal k A).tensorUnit.unit) m ≪≫
        dropSecond (Q := M) ((h.app Z).hom.trans.app m) (trivMap Z.1.toPseudofunctor e)).hom
      (trivMap a.1.toPseudofunctor (Iso.refl (𝟙 (Z.1.obj m))))
      (Iso.refl (𝟙 (Z.1.obj (a.1.obj m)))) := by
  let U := OppEnd.monoidal k A
  let I := U.tensorUnit.unit
  let lI := U.tensorUnit.lApp I
  let rZ := U.tensorUnit.rApp Z
  obtain ⟨d, hd, hS⟩ := he
  let tP := trivMap a.1.toPseudofunctor (Iso.refl (𝟙 (Z.1.obj m)))
  let tm := Iso.refl (𝟙 (Z.1.obj (a.1.obj m)))
  let tZ (m : M) := trivMap Z.1.toPseudofunctor (Iso.refl (𝟙 m))
  let κ := acrossIso (Q := M) (natSquare k A h.squares rZ m) tP tm
  let κy := acrossIso (Q := M) (natSquare k A h.squares lI m)
    (trivMap a.1.toPseudofunctor (Iso.refl (𝟙 m))) (Iso.refl (𝟙 (a.1.obj m)))
  let κ₁ := acrossIso (Q := M) (rightSquare k A h.squares rZ I m) tP tm
  let κ₂ := acrossIso (Q := M) (leftSquare k A h.squares Z lI m)
    (trivMap a.1.toPseudofunctor (tZ m)) (tZ (a.1.obj m))
  have hR := rightSquare_split k A h rZ I m
  have hL := leftSquare_split k A h Z lI m
  have hc := (cocycle_iff k A h.squares h.monoidality Z I I).1 (h.cocycle Z I I) m
  have h₁ : κ₁.hom ≫ (splitIso k A (h.monoidality Z I) m).hom =
      (splitIso k A (h.monoidality (U.tensorObj Z I) I) m).hom ≫ κ.hom ▷ _ := by
    have h₀ := core_acrossComm (Q := M) (e := tP) (e' := tm) hR (isUnitSquare_acrossIso (Q := M))
      (core_isUnitSquare_pasteNat (Q := M)
        (T := (rZ.hom.trans.naturality ((h.app I).hom.trans.app m)).symm)
        (isUnitSquare_acrossIso (Q := M) (e := tP) (e' := tm))
        (IsUnitSquare.refl (Q := M) (Z.1.map ((h.app I).hom.trans.app m))))
    refine h₀.trans (congrArg (_ ≫ ·) ?_)
    exact (congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans (Category.comp_id _)
  have h₂ : κ₂.hom ≫ (splitIso k A (h.monoidality Z I) m).hom =
      (splitIso k A (h.monoidality Z (U.tensorObj I I)) m).hom ≫
        ((h.app Z).hom.trans.app m ◁ Z.1.map₂ κy.hom : _) := by
    have h₀ := core_acrossComm (Q := M) (e := trivMap a.1.toPseudofunctor (tZ m))
      (e' := tZ (a.1.obj m)) hL (isUnitSquare_acrossIso (Q := M))
      (core_isUnitSquare_pasteNat (Q := M)
        (core_isUnitSquare_naturality (P := M) (h.app Z).hom.trans (Iso.refl (𝟙 m)))
        (core_isUnitSquare_mapSquare (Q := M) Z.1.toPseudofunctor
          (isUnitSquare_acrossIso (Q := M) (e := trivMap a.1.toPseudofunctor (Iso.refl (𝟙 m)))
            (e' := Iso.refl (𝟙 (a.1.obj m))))))
    refine h₀.trans (congrArg (_ ≫ ·) ?_)
    exact (congrArg (· ≫ _) (Bicategory.id_whiskerRight _ _)).trans (Category.id_comp _)
  have h₃ : (regroupIso k A h.squares Z I I m).hom ≫ κ₁.hom = κ₂.hom := by
    let r := readLeft k A Z lI
    have hA : IsUnitSquare (Q := M) (natSquare k A h.squares (U.assocApp Z I I) m).inv
        (regroupIso k A h.squares Z I I m).inv
        (trivMap a.1.toPseudofunctor (readAssoc k A Z I I m)) tm :=
      core_isUnitSquare_of_legsComm (Q := M) (f := Iso.refl _) (f' := Iso.refl _)
        (natSquare_assoc k A h.squares Z I I m)
        (Category.comp_id _) (Category.comp_id _) (core_isUnitSquare_isoSquare (Q := M) _)
    have hB : IsUnitSquare (Q := M) (natSquare k A h.squares (U.tensorHom (𝟙 Z) lI) m).inv κ₂.hom
        (trivMap a.1.toPseudofunctor (r m ≪≫ tZ m)) (r (a.1.obj m) ≪≫ tZ (a.1.obj m)) :=
      core_isUnitSquare_of_legsComm (Q := M) (core_legsConj (Q := M)
        (a.1.toPseudofunctor.map₂Iso (r m)) (r (a.1.obj m)) _)
        (IsTriv.map₂ (Q := M) a.1.toPseudofunctor (ex := r m ≪≫ tZ m) (ey := tZ m) rfl) rfl
        (isUnitSquare_acrossIso (Q := M) (e := trivMap a.1.toPseudofunctor (tZ m))
          (e' := tZ (a.1.obj m)))
    have hl := ((core_legsConj (Q := M) (a.1.toPseudofunctor.map₂Iso (readRight k A rZ I m))
      (readRight k A rZ I (a.1.obj m)) (natSquare k A h.squares (U.tensorHom rZ (𝟙 I)) m)).inv
        (a.1.toPseudofunctor.map₂Iso (readRight k A rZ I m)) (readRight k A rZ I (a.1.obj m))).comp
      ((natSquare_map₂ k A h (U.twoUnitors.mu Z I).hom m).comp
        (natSquare_comp k A h (U.assocApp Z I I) (U.tensorHom (𝟙 Z) lI) m))
    have hi : κ₁.hom = (regroupIso k A h.squares Z I I m).inv ≫ κ₂.hom := by
      refine core_isUnitSquare_unique (Q := M)
        (isUnitSquare_acrossIso (Q := M) (e := tP) (e' := tm))
        (core_isUnitSquare_of_legsComm (Q := M) hl ?_ ?_
          (core_isUnitSquare_sqVPaste (Q := M) hA hB))
      · exact (IsTriv.inv (Q := M) (η := a.1.toPseudofunctor.map₂Iso (readRight k A rZ I m))
          (IsTriv.map₂ (Q := M) a.1.toPseudofunctor (ey := Iso.refl (𝟙 (Z.1.obj m)))
            (Category.comp_id _))).comp ((IsTriv.map₂ (Q := M) a.1.toPseudofunctor
              (isTriv_mu k A Z I m)).comp (IsTriv.mapComp_hom (Q := M) a.1.toPseudofunctor))
      · exact (IsTriv.inv (Q := M) (η := readRight k A rZ I (a.1.obj m)) (eg := tm)
          (Category.comp_id _)).comp ((isTriv_mu k A Z I (a.1.obj m)).comp (IsTriv.id (Q := M)))
    exact (congrArg (_ ≫ ·) hi).trans (Iso.hom_inv_id_assoc _ _)
  have hκ : κ.hom = _ := core_splitTrivSecond (Q := M) (s := splitIso k A (h.monoidality Z I) m)
    (sy := Z.1.map₂Iso (splitIso k A (h.monoidality I I) m) ≪≫ Z.1.mapComp _ _)
    (s₁ := splitIso k A (h.monoidality (U.tensorObj Z I) I) m)
    (s₂ := splitIso k A (h.monoidality Z (U.tensorObj I I)) m)
    (g := regroupIso k A h.squares Z I I m) (d := trivMap Z.1.toPseudofunctor d)
    (e := trivMap Z.1.toPseudofunctor e)
    (κy := Z.1.map₂ κy.hom) (κ₁ := κ₁.hom) (κ₂ := κ₂.hom) hc h₁ h₂ h₃ ?_ ?_
  · exact (isUnitSquare_acrossIso (Q := M)).of_eq rfl hκ
  · exact IsTriv.map₂ (Q := M) Z.1.toPseudofunctor (core_isTriv_across (Q := M) (o := a.1.obj m) hd
      (isUnitSquare_acrossIso (Q := M)))
  · exact (IsTriv.map₂ (Q := M) Z.1.toPseudofunctor (core_isTriv_congr (Q := M) hS rfl
      (congrArg (trivComp e) (Iso.trans_refl e)))).comp (IsTriv.mapComp_hom (Q := M)
        Z.1.toPseudofunctor)

/-- The naturality square of the half-braiding at the braid of the unit. -/
theorem isUnitSquare_natSquare_unitBraid (Z : LinearModuleEnd k A) (m : M)
    {e : ∀ m : M, (h.app (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (a.1.obj m)}
    (he : ∀ m, TrivialAt k A h.squares h.monoidality m (e m)) :
    IsUnitSquare (Q := M)
      (natSquare k A h.squares ((unitBraid (OppEnd.monoidal k A)).app Z) m).inv
      ((splitIso k A (h.monoidality (OppEnd.monoidal k A).tensorUnit.unit Z) m ≪≫
          dropFirst (Q := M) (e (Z.1.obj m)) ((h.app Z).hom.trans.app m)) ≪≫
        (splitIso k A (h.monoidality Z (OppEnd.monoidal k A).tensorUnit.unit) m ≪≫
          dropSecond (Q := M) ((h.app Z).hom.trans.app m)
            (trivMap Z.1.toPseudofunctor (e m))).symm).hom
      (trivMap a.1.toPseudofunctor (readUnitBraid k A Z m)) (readUnitBraid k A Z (a.1.obj m)) := by
  let U := OppEnd.monoidal k A
  let I := U.tensorUnit.unit
  let u := (unitBraid U).app Z
  let c : u ≫ U.tensorUnit.rApp Z ≅ U.tensorUnit.lApp Z :=
    α_ _ _ _ ≪≫ whiskerLeftIso (U.tensorUnit.lApp Z) (U.rInvHomId Z) ≪≫ ρ_ _
  have hc (m : M) : IsTriv (Q := M) (cellApp k A c.hom m)
      (trivComp (Q := M) (readUnitBraid k A Z m) (Iso.refl (𝟙 (Z.1.obj m))))
      (Iso.refl (𝟙 (Z.1.obj m))) :=
    IsTriv.comp (Q := M) IsTriv.associator_hom
      ((IsTriv.whiskerLeft (isTriv_rInvHomId k A Z m)).comp IsTriv.rightUnitor_hom)
  let t := trivMap a.1.toPseudofunctor (readUnitBraid k A Z m)
  let t' := readUnitBraid k A Z (a.1.obj m)
  let κ := acrossIso (Q := M) (natSquare k A h.squares u m) t t'
  have h₁ := core_isUnitSquare_of_legsComm (Q := M)
    (e := trivMap a.1.toPseudofunctor
      (trivComp (readUnitBraid k A Z m) (Iso.refl (𝟙 (Z.1.obj m)))))
    (e' := trivComp t' (Iso.refl (𝟙 (Z.1.obj (a.1.obj m)))))
    (natSquare_comp k A h u (U.tensorUnit.rApp Z) m)
    (IsTriv.mapComp_hom (Q := M) a.1.toPseudofunctor) (IsTriv.id (Q := M))
    (core_isUnitSquare_sqVPaste (Q := M) (isUnitSquare_acrossIso (Q := M) (e := t) (e' := t'))
      (isUnitSquare_natSquare_rApp k A h Z m (he m)))
  have h₂ := core_isUnitSquare_of_legsComm (Q := M)
    (e := trivMap a.1.toPseudofunctor
      (trivComp (readUnitBraid k A Z m) (Iso.refl (𝟙 (Z.1.obj m)))))
    (e' := trivComp t' (Iso.refl (𝟙 (Z.1.obj (a.1.obj m)))))
    (natSquare_map₂ k A h c.hom m) (IsTriv.map₂ (Q := M) a.1.toPseudofunctor (hc m))
    (hc (a.1.obj m)) (isUnitSquare_natSquare_lApp k A h Z m (he (Z.1.obj m)))
  have hκ := core_isUnitSquare_unique (Q := M) h₁ h₂
  exact (isUnitSquare_acrossIso (Q := M)).of_eq rfl ((Iso.eq_comp_inv _).2 hκ)

end FurtherProofs.EmergentFermions

end
