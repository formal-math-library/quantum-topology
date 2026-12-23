/-
Composite half-braidings of module endofunctors at the unit.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.UnitPassage.Trivialisation

/-!
# Composite half-braidings at the unit

The trivialisation of a composite half-braiding at the unit is composed of those of its factors.

* `FurtherProofs.EmergentFermions.trivialAt_tensorFamily`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o : Q}

/-- Pasted squares of trivialised 1-morphisms. -/
theorem core_isTriv_pasteNat {u v w x x' y y' : o ⟶ o} {n : u ≫ x' ≅ x ≫ v} {m : v ≫ y' ≅ y ≫ w}
    {tu : u ≅ 𝟙 o} {tv : v ≅ 𝟙 o} {tw : w ≅ 𝟙 o} {tx : x ≅ 𝟙 o} {tx' : x' ≅ 𝟙 o} {ty : y ≅ 𝟙 o}
    {ty' : y' ≅ 𝟙 o} (hn : IsTriv n.hom (trivComp tu tx') (trivComp tx tv))
    (hm : IsTriv m.hom (trivComp tv ty') (trivComp ty tw)) :
    IsTriv (pasteNat n m).hom (trivComp tu (trivComp tx' ty')) (trivComp (trivComp tx ty) tw) :=
  IsTriv.associator_inv.comp (hn.whiskerRight.comp (IsTriv.associator_hom.comp
    (hm.whiskerLeft.comp IsTriv.associator_inv)))

/-- The image of a square of trivialised 1-morphisms. -/
theorem core_isTriv_mapSquare {P : Type u₁} [Bicategory.{w₁, v₁} P] (K : P ⥤ᵖ Q) {p : P}
    {u v x x' : p ⟶ p} {n : u ≫ x' ≅ x ≫ v} {tu : u ≅ 𝟙 p} {tv : v ≅ 𝟙 p} {tx : x ≅ 𝟙 p}
    {tx' : x' ≅ 𝟙 p} (hn : IsTriv n.hom (trivComp tu tx') (trivComp tx tv)) :
    IsTriv (K.mapSquare n).hom (trivComp (trivMap K tu) (trivMap K tx'))
      (trivComp (trivMap K tx) (trivMap K tv)) :=
  (IsTriv.mapComp_hom K).inv.comp ((IsTriv.map₂ K hn).comp (IsTriv.mapComp_hom K))

/-- A square that commutes with a square of trivialised 1-morphisms. -/
theorem core_isTriv_of_squareComm {u v x x' y y' : o ⟶ o} {n : u ≫ x' ≅ x ≫ v}
    {m : u ≫ y' ≅ y ≫ v} {σ : x ≅ y} {σ' : x' ≅ y'} (H : SquareComm n m σ.hom σ'.hom)
    {tu : u ≅ 𝟙 o} {tv : v ≅ 𝟙 o} {ty : y ≅ 𝟙 o} {ty' : y' ≅ 𝟙 o}
    (hm : IsTriv m.hom (trivComp tu ty') (trivComp ty tv)) :
    IsTriv n.hom (trivComp tu (σ' ≪≫ ty')) (trivComp (σ ≪≫ ty) tv) := by
  have hσ : IsTriv (σ.hom ▷ v) (trivComp (σ ≪≫ ty) tv) (trivComp ty tv) :=
    IsTriv.whiskerRight rfl
  have hσ' : IsTriv (u ◁ σ'.hom) (trivComp tu (σ' ≪≫ ty')) (trivComp tu ty') :=
    IsTriv.whiskerLeft rfl
  have h : n.hom = (u ◁ σ'.hom ≫ m.hom) ≫ (whiskerRightIso σ v).inv := by
    rw [H]
    simp
  rw [h]
  exact (hσ'.comp hm).comp (IsTriv.inv (η := whiskerRightIso σ v) hσ)

/-- Two pairs of factors of trivialised 1-morphisms, merged. -/
theorem core_isTriv_mergeIso {e₁ e₂ e₃ e₄ f₂ f₃ E : o ⟶ o} {N : f₂ ≫ f₃ ≅ e₂ ≫ e₃} {ν : E ≅ e₃ ≫ e₄}
    {t₁ : e₁ ≅ 𝟙 o} {t₂ : e₂ ≅ 𝟙 o} {t₃ : e₃ ≅ 𝟙 o} {t₄ : e₄ ≅ 𝟙 o} {s₂ : f₂ ≅ 𝟙 o} {s₃ : f₃ ≅ 𝟙 o}
    {tE : E ≅ 𝟙 o} (hN : IsTriv N.hom (trivComp s₂ s₃) (trivComp t₂ t₃))
    (hν : IsTriv ν.hom tE (trivComp t₃ t₄)) :
    IsTriv (mergeIso N ν).hom (trivComp (trivComp t₁ s₂) (trivComp s₃ t₄))
      (trivComp (trivComp t₁ t₂) tE) :=
  IsTriv.associator_hom.comp ((IsTriv.whiskerLeft (IsTriv.associator_inv.comp
    (hN.whiskerRight.comp IsTriv.associator_hom))).comp
      (IsTriv.associator_inv.comp (IsTriv.whiskerLeft hν.inv)))

/-- Split factors of trivialised 1-morphisms. -/
theorem core_isTriv_readComp {f f' g g' : o ⟶ o} {a : f ≅ f'} {b : g ≅ g'} {tf : f ≅ 𝟙 o}
    {tf' : f' ≅ 𝟙 o} {tg : g ≅ 𝟙 o} {tg' : g' ≅ 𝟙 o} (ha : IsTriv a.hom tf tf')
    (hb : IsTriv b.hom tg tg') : IsTriv (readComp a b).hom (trivComp tf tg) (trivComp tf' tg') :=
  ha.whiskerRight.comp hb.whiskerLeft

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b : LinearModuleEnd k A} {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a}
  {g : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b}

/-- **The trivialisation of a composite half-braiding at the unit** is composed of those of its
factors. -/
theorem trivialAt_tensorFamily {n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h}
    {n' : FamilySquares (OppEnd.monoidal k A).toTensorAssociator g}
    {Rh : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y}
    {Rg : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator g X Y} {m : M}
    {e : (h (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app (b.1.obj m) ≅
      𝟙 (a.1.obj (b.1.obj m))}
    {e' : (g (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (b.1.obj m)}
    (he : TrivialAt k A n Rh (b.1.obj m) e) (he' : TrivialAt k A n' Rg m e') :
    TrivialAt k A (tensorFamilySquares n n')
      (tensorMonoidality (OppEnd.monoidal k A).pentagonator Rh Rg) m
      (readTensorFamily k A h g (OppEnd.monoidal k A).tensorUnit.unit m ≪≫
        trivComp (Q := M) (trivMap a.1.toPseudofunctor e') e) := by
  let U := OppEnd.monoidal k A
  let I := U.tensorUnit.unit
  obtain ⟨d, hd, hS⟩ := he
  obtain ⟨d', hd', hS'⟩ := he'
  refine ⟨readTensorFamily k A h g (U.tensorObj I I) m ≪≫
    trivComp (Q := M) (trivMap a.1.toPseudofunctor d') d, ?_, ?_⟩
  · have hp := core_isTriv_of_squareComm (Q := M)
      (σ := readTensorFamily k A h g (U.tensorObj I I) m) (σ' := readTensorFamily k A h g I m)
      (squareComm_natSquare_tensorFamily k A n n' (U.tensorUnit.lApp I) m)
      (core_isTriv_pasteNat (Q := M)
        (core_isTriv_mapSquare (Q := M) (P := M) a.1.toPseudofunctor hd') hd)
    exact core_isTriv_congr (Q := M) hp (congrArg (fun t ↦ trivComp (Q := M) t _)
      (trivMap_comp (Q := M) (P := M) b.1.toPseudofunctor a.1.toPseudofunctor _).symm) rfl
  · let t := trivComp (Q := M) (trivMap a.1.toPseudofunctor e') e
    have hr : IsTriv (Q := M) (readComp (readTensorFamily k A h g I m)
        (I.1.toPseudofunctor.map₂Iso (readTensorFamily k A h g I m))).hom
        (trivComp (Q := M) (readTensorFamily k A h g I m ≪≫ t)
          (trivMap I.1.toPseudofunctor (readTensorFamily k A h g I m ≪≫ t)))
        (trivComp (Q := M) t (trivMap I.1.toPseudofunctor t)) :=
      core_isTriv_readComp (Q := M) rfl (IsTriv.map₂ (Q := M) (P := M) I.1.toPseudofunctor rfl)
    have hN : IsTriv (Q := M) (readMiddle k A h g I I m).hom
        (trivComp (Q := M) (trivMap a.1.toPseudofunctor (trivMap I.1.toPseudofunctor e')) e)
        (trivComp (Q := M) e (trivMap I.1.toPseudofunctor (trivMap a.1.toPseudofunctor e'))) := by
      have h₀ := IsTriv.square (Q := M) (eu := e)
        (naturality_trivMap (Q := M) (P := M) (h I).hom.trans e')
      exact core_isTriv_congr (Q := M) h₀ (congrArg (fun t ↦ trivComp (Q := M) t _)
        (trivMap_comp (Q := M) (P := M) I.1.toPseudofunctor a.1.toPseudofunctor _))
        (congrArg (trivComp (Q := M) _)
          (trivMap_comp (Q := M) (P := M) a.1.toPseudofunctor I.1.toPseudofunctor _))
    have hm : IsTriv (Q := M) (readTensorMonoidal k A h g I I m (splitIso k A (Rh I I) (b.1.obj m))
        (splitIso k A (Rg I I) m)).hom (readTensorFamily k A h g (U.tensorObj I I) m ≪≫
          trivComp (Q := M) (trivMap a.1.toPseudofunctor d') d)
        (trivComp (Q := M) t (trivMap I.1.toPseudofunctor t)) :=
      IsTriv.comp (Q := M) rfl (IsTriv.comp (Q := M) (core_isTriv_readComp (Q := M)
        ((IsTriv.map₂ (Q := M) (P := M) a.1.toPseudofunctor hS').comp
          (IsTriv.mapComp_hom (Q := M) (P := M) a.1.toPseudofunctor)) hS)
        (core_isTriv_mergeIso (Q := M) hN
          (IsTriv.mapComp_hom (Q := M) (P := M) I.1.toPseudofunctor)))
    rw [← splitIso_tensorMonoidality k A Rh Rg I I m] at hm
    exact (congrArg (_ ≫ ·) hr.symm).trans ((Category.assoc _ _ _).symm.trans hm)

end FurtherProofs.EmergentFermions

end
