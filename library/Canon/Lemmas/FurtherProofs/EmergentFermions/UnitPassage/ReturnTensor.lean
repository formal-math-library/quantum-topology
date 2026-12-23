/-
The return past the unit of a tensor product of half-braided module endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TrivialisedTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Composite
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Factors
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Return

/-!
# Returns past the unit and tensor products

The trivialised return past the unit of a tensor product of half-braided module endofunctors is
pasted from those of the factors.

* `FurtherProofs.EmergentFermions.IsTrivialReturn.isTensorTrivialisation`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o : Q}
  {A B D A' B' D' b b' f₁ f₂ g₁ g₂ X₁ X₂ Y₁ Y₂ : o ⟶ o}
  {tA : A ≅ 𝟙 o} {tB : B ≅ 𝟙 o} {tD : D ≅ 𝟙 o} {tA' : A' ≅ 𝟙 o} {tB' : B' ≅ 𝟙 o} {tD' : D' ≅ 𝟙 o}
  {tb : b ≅ 𝟙 o} {tb' : b' ≅ 𝟙 o}
  {tf₁ : f₁ ≅ 𝟙 o} {tf₂ : f₂ ≅ 𝟙 o} {tg₁ : g₁ ≅ 𝟙 o} {tg₂ : g₂ ≅ 𝟙 o}
  {tX₁ : X₁ ≅ 𝟙 o} {tX₂ : X₂ ≅ 𝟙 o} {tY₁ : Y₁ ≅ 𝟙 o} {tY₂ : Y₂ ≅ 𝟙 o}

/-- A trivialised endomorphism between cancelling 1-morphisms is trivialised. -/
theorem core_isTriv_firstTensorCell {T : b ≫ b' ≅ 𝟙 o} {u : A ≫ A' ≅ 𝟙 o}
    (hT : IsTriv T.hom (trivComp tb tb') (Iso.refl _))
    (hu : IsTriv u.hom (trivComp tA tA') (Iso.refl _)) :
    IsTriv (𝟙 (A ≫ (b ≫ b') ≫ A') ⊗≫ A ◁ (T.hom ▷ A') ⊗≫ u.hom ⊗≫ 𝟙 (𝟙 o))
      (trivComp tA (trivComp (trivComp tb tb') tA')) (Iso.refl _) :=
  core_isTriv_tensorCell (u := u.symm) hT hu.inv

/-- A double passage trivialised factor by factor is trivialised. -/
theorem core_isTriv_firstFactorsCell {u₁ : B ≫ B' ≅ 𝟙 o} {V : A ≫ b ≫ B ≅ f₁ ≫ D ≫ f₂}
    {R : B' ≫ b' ≫ A' ≅ g₂ ≫ D' ≫ g₁} {rc : X₁ ≅ f₂ ≫ g₂} {rt : X₁ ⟶ X₂} {ri : X₂ ≅ 𝟙 o}
    {u₂ : D ≫ D' ≅ 𝟙 o} {lc : Y₁ ≅ f₁ ≫ g₁} {lt : Y₁ ⟶ Y₂} {li : Y₂ ≅ 𝟙 o}
    (hu₁ : IsTriv u₁.hom (trivComp tB tB') (Iso.refl _))
    (hV : IsTriv V.hom (trivComp tA (trivComp tb tB)) (trivComp tf₁ (trivComp tD tf₂)))
    (hR : IsTriv R.hom (trivComp tB' (trivComp tb' tA')) (trivComp tg₂ (trivComp tD' tg₁)))
    (hrc : IsTriv rc.hom tX₁ (trivComp tf₂ tg₂)) (hrt : IsTriv rt tX₁ tX₂)
    (hri : IsTriv ri.hom tX₂ (Iso.refl _)) (hu₂ : IsTriv u₂.hom (trivComp tD tD') (Iso.refl _))
    (hlc : IsTriv lc.hom tY₁ (trivComp tf₁ tg₁)) (hlt : IsTriv lt tY₁ tY₂)
    (hli : IsTriv li.hom tY₂ (Iso.refl _)) :
    IsTriv (𝟙 (A ≫ (b ≫ b') ≫ A') ⊗≫ (A ≫ b) ◁ (u₁.inv ▷ (b' ≫ A')) ⊗≫
        V.hom ▷ (B' ≫ b' ≫ A') ⊗≫ (f₁ ≫ D ≫ f₂) ◁ R.hom ⊗≫
        (f₁ ≫ D) ◁ ((rc.inv ≫ rt ≫ ri.hom) ▷ (D' ≫ g₁)) ⊗≫ f₁ ◁ (u₂.hom ▷ g₁) ⊗≫
        (lc.inv ≫ lt ≫ li.hom) ⊗≫ 𝟙 (𝟙 o))
      (trivComp tA (trivComp (trivComp tb tb') tA')) (Iso.refl _) :=
  core_isTriv_factorsCell (u₁ := u₁.symm) (u₂ := u₂.symm) hu₁.inv hV hR hrc hrt hri hu₂.inv hlc hlt
    hli

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

/-- **The trivialised return of a tensor product past the unit** is pasted from those of the
factors. -/
theorem IsTrivialReturn.isTensorTrivialisation (L : TensorLaws (OppEnd.monoidal k A))
    {X X' : HalfBraided (OppEnd.monoidal k A)} {t t' T} (ht : IsTrivialReturn X.braiding t)
    (ht' : IsTrivialReturn X'.braiding t')
    (hT : IsTrivialReturn (L.tensorBraiding X.braiding X'.braiding) T) :
    IsTensorTrivialisation (W := X) (W' := X') (Y := unitBraided (centreUnitOppEnd k A)) t t'
      T := by
  let U := OppEnd.monoidal k A
  let I := U.tensorUnit.unit
  let a := X.obj
  let b := X'.obj
  let u := (unitHalfBraiding k A).app
  obtain ⟨e, he⟩ := ht
  obtain ⟨e', he'⟩ := ht'
  obtain ⟨d, hd⟩ := hT
  refine eq_of_cellApp fun m ↦ ?_
  have hT := core_isTriv_congr (Q := M) (hd m).2 (congrArg (trivComp (Q := M) · _)
    ((hd m).1.unique (trivialAt_tensorFamily k A (he (b.1.obj m)).1 (he' m).1))) rfl
  have h₁ := core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
    (reads_leftComp k A a (X'.braiding.app I) (u b) m)
    (IsTriv.mapComp_hom (Q := M) (P := M) a.1.toPseudofunctor (ex := e' m)
      (ey := readUnitBraid k A b m))) rfl (core_trivComp_trans (Q := M) _ _ _ _)
  have h₂ := core_isTriv_of_reads (Q := M) (reads_leftMap₂ k A t'.hom a m)
    (core_isTriv_congr (Q := M) (IsTriv.map₂ (Q := M) (P := M) a.1.toPseudofunctor (he' m).2) rfl
      (core_trivMap_refl (Q := M) a.1.toPseudofunctor _))
  have h₃ : IsTriv (Q := M) (cellIso k A (U.tensorIdIso a (U.tensorObj b I)) m).hom
      (readLeft k A a (𝟙 (U.tensorObj b I)) m ≪≫ a.1.mapId _) (Iso.refl _) :=
    (congrArg (· ≫ _) (OppEnd.cellApp_tensorIdIso k A a (U.tensorObj b I) m)).trans
      (Category.comp_id _)
  have h₄ := core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
    (reads_rightComp k A (X.braiding.app I) (u a) b m) (IsTriv.id (Q := M)
      (ef := trivComp (Q := M) (e (b.1.obj m)) (readUnitBraid k A a (b.1.obj m))))) rfl
    (core_trivComp_trans (Q := M) _ _ _ _)
  have h₅ := core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
    (reads_rightMap₂ k A t.hom b m) (he (b.1.obj m)).2) rfl (Iso.trans_refl _)
  have h₆ : IsTriv (Q := M) (cellIso k A (U.tensorIdIso (U.tensorObj a I) b) m).hom
      (readRight k A (𝟙 (U.tensorObj a I)) b m) (Iso.refl _) :=
    ((congrArg (· ≫ _) (OppEnd.cellApp_tensorIdIso k A (U.tensorObj a I) b m)).trans
      (core_readUnitRight (Q := M) ((U.tensorObj a I).1.mapId (b.1.obj m)))).trans
        (Category.comp_id _)
  have key := core_isTriv_firstFactorsCell (Q := M) (u₁ := cellIso k A (U.assocCounitIso I a b) m)
    (V := cellIso k A (hexagonCell X.braiding.app X'.braiding.app I) m)
    (R := cellIso k A (unitMonoidality U a b) m)
    (lc := cellIso k A (leftComp (S := U.toTensorAssociator) a (X'.braiding.app I) (u b)) m)
    (li := cellIso k A (U.tensorIdIso a (U.tensorObj b I)) m)
    (u₂ := cellIso k A (U.assocCounitIso a I b) m)
    (rc := cellIso k A (rightComp (S := U.toTensorAssociator) (X.braiding.app I) (u a) b) m)
    (ri := cellIso k A (U.tensorIdIso (U.tensorObj a I) b) m)
    (isTriv_assocCounitIso k A m I a b) (isTriv_hexagonCell k A (e (b.1.obj m)) (e' m))
    (isTriv_unitMonoidality k A a b m) h₄ h₅ h₆ (isTriv_assocCounitIso k A m a I b) h₁ h₂ h₃
  exact IsTriv.eq (Q := M) (core_isTriv_firstTensorCell (Q := M) (T := cellIso k A T m)
    (u := cellIso k A (U.assocCounitIso a b I) m) hT (isTriv_assocCounitIso k A m a b I)) key

end FurtherProofs.EmergentFermions

end
