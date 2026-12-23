/-
The squares of composite half-braidings over the endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquareTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionSquareTensor

/-!
# Squares of composite half-braidings

The transformations `h_T : X T ⟶ T X` and `g_T : Y T ⟶ T Y` of module 2-functors over the
endofunctors compose to `X Y T ⟶ T X Y`. The composite is made of the two factors, each tensored
with an identity, and of three associators, whose components are identities. So its squares with
the endofunctors are pasted from those of the factors.

* `FurtherProofs.EmergentFermions.actionSquare_eq_underComp`,
  `FurtherProofs.EmergentFermions.actionSquare_assocInv`: composites and associators.
* `FurtherProofs.EmergentFermions.actionSquare_tensorFamily`: composite half-braidings.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory (pasteNat)
open HigherFusion.LinearModuleEnd (cellIso)
open HigherFusion.ModuleTwoFunctor (assocTransformationInv assocχIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {F : D ⥤ᵖ Q}
  {a : D} {o : Q}

/-- The square of a comparison between identities. -/
theorem core_actionUnderUnit {x y : F.obj a ⟶ o} (e : x ≅ y) {K : x ≫ 𝟙 o ≅ (F.map (𝟙 a) ≫ 𝟙 _) ≫ y}
    {i : 𝟙 (F.obj a) ≅ F.map (𝟙 a) ≫ 𝟙 _} (hi : i.inv = (ρ_ _).hom ≫ (F.mapId a).hom)
    (hK : K = whiskerRightIso e (𝟙 o) ≪≫ ρ_ y ≪≫ (λ_ y).symm ≪≫ whiskerRightIso i y) :
    whiskerRightIso (ρ_ _).symm y ≪≫ K.symm = underUnit F e.symm := by
  subst hK
  ext
  simp [underUnit, hi]

/-- The square of an identity. -/
theorem core_actionUnderRefl {x : F.obj a ⟶ o} {K : x ≫ 𝟙 o ≅ (F.map (𝟙 a) ≫ 𝟙 _) ≫ x}
    {i : 𝟙 (F.obj a) ≅ F.map (𝟙 a) ≫ 𝟙 _} (hi : i.inv = (ρ_ _).hom ≫ (F.mapId a).hom)
    (hK : K = ρ_ x ≪≫ (λ_ x).symm ≪≫ whiskerRightIso i x) :
    whiskerRightIso (ρ_ _).symm x ≪≫ K.symm = underUnit F (Iso.refl x) := by
  subst hK
  ext
  simp [underUnit, hi]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {P Q R : ModuleTwoFunctor (evalModule k A) (evalModule k A)}

/-- The square of a composite. -/
theorem actionSquare_eq_underComp (θ : P ⟶ Q) (θ' : Q ⟶ R) (G : LinearModuleEnd k A) (m : M) :
    actionSquare (θ ≫ θ') G m = underComp (P := M) (D := M) G.1.toPseudofunctor
      (actionSquare θ G m) (actionSquare θ' G m) :=
  core_eq_underComp (P := M) (D := M) (actionSquare_comp θ θ' G m)

/-- The square of an associator. -/
theorem actionSquare_assocInv (E F G : ModuleTwoFunctor (evalModule k A) (evalModule k A))
    (H : LinearModuleEnd k A) (m : M) : actionSquare (assocTransformationInv E F G) H m =
      underUnit (P := M) (D := M) H.1.toPseudofunctor (assocχIso E F G H m) :=
  core_actionUnderUnit (D := M) (Q := M) (F := H.1.toPseudofunctor) (assocχIso E F G H m).symm
    (i := ((evalModule k A).actIdIso H _).symm) rfl rfl

variable (X Y Z : LinearModuleEnd k (evalModule k A)) (G : LinearModuleEnd k A) (m : M)

/-- The square of an inverse associator. -/
theorem legsComm_actionSquare_assocInv :
    LegsComm (actionSquare ((OppEnd.monoidal k (evalModule k A)).assocInvApp X Y Z).hom G m)
      (underUnit (P := M) (D := M) G.1.toPseudofunctor (assocχIso Z.1 Y.1 X.1 G m).symm)
      (G.1.map₂ (OppEnd.readAssocInv k (evalModule k A) X Y Z m).hom)
      (OppEnd.readAssocInv k (evalModule k A) X Y Z (G.1.obj m)).hom := by
  let S := OppEnd.monoidal k (evalModule k A)
  have h := (isModuleModification_iff _).1 (S.assocUnitIso X Y Z).hom.hom.2 G m
  have e : actionSquare (𝟙 (Z.1.comp (Y.1.comp X.1))) G m = underUnit (P := M) (D := M)
      G.1.toPseudofunctor (Iso.refl _) :=
    core_actionUnderRefl (D := M) (Q := M) (F := G.1.toPseudofunctor)
      (i := ((evalModule k A).actIdIso G _).symm) rfl rfl
  have e' := (actionSquare_eq_underComp (S.assocApp X Y Z).hom (S.assocInvApp X Y Z).hom G m).trans
    (congrArg (fun n ↦ underComp (P := M) (D := M) G.1.toPseudofunctor n _)
      (actionSquare_assocInv Z.1 Y.1 X.1 G m))
  exact legsComm_underUnit_symm (P := M) (D := M) (i := OppEnd.readAssoc k (evalModule k A) X Y Z m)
    (i' := OppEnd.readAssoc k (evalModule k A) X Y Z (G.1.obj m))
    (u := cellIso k (evalModule k A) (S.assocUnitIso X Y Z) m)
    (u' := cellIso k (evalModule k A) (S.assocUnitIso X Y Z) (G.1.obj m)) rfl rfl
    ((congrArg₂ (fun p q ↦ LegsComm p q _ _) e e').mp h)

variable {a b T : LinearModuleEnd k (evalModule k A)}

/-- **The square of a composite half-braiding** is pasted from those of the factors. -/
theorem actionSquare_tensorFamily
    (h : BraidFamily (OppEnd.monoidal k (evalModule k A)).toTensorAssociator a)
    (g : BraidFamily (OppEnd.monoidal k (evalModule k A)).toTensorAssociator b)
    (T : LinearModuleEnd k (evalModule k A)) :
    LegsComm (actionSquare (tensorFamily h g T).hom G m)
      (Bicategory.conjSquare (underComp (P := M) (D := M) G.1.toPseudofunctor
          (pasteNat (exchangeNat a.1 G ((g T).hom.trans.app m))
            (a.1.toPseudofunctor.mapSquare (actionSquare (g T).hom G m)))
          (Bicategory.conjSquare (pasteNat (actionSquare (h T).hom G (b.1.obj m))
              ((h T).hom.trans.naturality (b.1.χApp G m)).symm)
            (assocχIso b.1 T.1 a.1 G m).symm (assocχIso b.1 a.1 T.1 G m).symm))
        (assocχIso T.1 b.1 a.1 G m) (Iso.refl _))
      (G.1.map₂ (OppEnd.readTensorFamily k (evalModule k A) h g T m).hom)
      (OppEnd.readTensorFamily k (evalModule k A) h g T (G.1.obj m)).hom := by
  let S := OppEnd.monoidal k (evalModule k A)
  have e : actionSquare (tensorFamily h g T).hom G m = underComp (P := M) (D := M)
      G.1.toPseudofunctor (actionSquare (S.assocApp a b T).hom G m)
      (underComp (P := M) (D := M) G.1.toPseudofunctor
        (actionSquare (S.tensorHom (𝟙 a) (g T)).hom G m)
        (underComp (P := M) (D := M) G.1.toPseudofunctor
          (actionSquare (S.assocInvApp a T b).hom G m)
          (underComp (P := M) (D := M) G.1.toPseudofunctor
            (actionSquare (S.tensorHom (h T) (𝟙 b)).hom G m)
            (actionSquare (S.assocApp T a b).hom G m)))) :=
    (actionSquare_eq_underComp _ _ G m).trans (congrArg (underComp (P := M) (D := M) _ _)
      ((actionSquare_eq_underComp _ _ G m).trans (congrArg (underComp (P := M) (D := M) _ _)
        ((actionSquare_eq_underComp _ _ G m).trans (congrArg (underComp (P := M) (D := M) _ _)
          (actionSquare_eq_underComp _ _ G m))))))
  rw [e]
  have ha : ∀ X Y Z : LinearModuleEnd k (evalModule k A), LegsComm
      (actionSquare (S.assocApp X Y Z).hom G m)
      (underUnit (P := M) (D := M) G.1.toPseudofunctor (assocχIso Z.1 Y.1 X.1 G m))
      (G.1.map₂ (OppEnd.readAssoc k (evalModule k A) X Y Z m).hom)
      (OppEnd.readAssoc k (evalModule k A) X Y Z (G.1.obj m)).hom :=
    fun X Y Z ↦ core_legsComm_underUnit (P := M) (D := M) (actionSquare_assocInv Z.1 Y.1 X.1 G m)
  exact underComp_five (P := M) (D := M) (ha a b T) (actionSquare_tensorLeft a (g T) G m)
    (legsComm_actionSquare_assocInv a T b G m) (actionSquare_tensorRight (h T) b G m) (ha T a b)

end FurtherProofs.EmergentFermions

end
