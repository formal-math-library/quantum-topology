/-
Naturality of the unit equation of a module 2-functor.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.UnitCells.Tensor
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.UnitEquation

/-!
# The unit equation is natural

The unit equation of a module 2-functor moves along 1-morphisms of the 2-category that acts and of
the module at which the unit cells are natural, and cells that satisfy it at the unit are natural.

* `FurtherProofs.EmergentFermions.UnitAt.of_natural`: moving along a 1-morphism.
* `FurtherProofs.EmergentFermions.UnitAt.natural`: the naturality of unit cells.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open ModuleTwoFunctorData ActionData Pseudofunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F : ModuleTwoFunctorData A B}
  {m m' : M} {γ : F.UnitCell m} {γ' : F.UnitCell m'} {x : m ⟶ m'} {a a' : C}

/-- Natural unit cells are natural after the action. -/
theorem overCell_actTriangle (f : a ⟶ a')
    {ν : B.actHom (𝟙 MC.tensorUnit.unit) (F.map x) ≫ B.unitApp (F.obj m') ≅
      B.unitApp (F.obj m) ≫ F.map x}
    (h : B.actHom (𝟙 MC.tensorUnit.unit) (F.map x) ◁ γ'.hom ≫
        (pasteNat (F.χNat (𝟙 MC.tensorUnit.unit) x) (F.mapSquare (A.unitNat x))).hom =
      ν.hom ≫ γ.hom ▷ F.map x) :
    F.OverCell (F.compOver (actOver F f (F.χNat (𝟙 MC.tensorUnit.unit) x)) (actTriangle F a' γ'))
      (F.compOver (actTriangle F a γ) (F.χNat f x)) (B.actNat (idNat f) ν).hom
      (A.actNat (idNat f) (A.unitNat x)).hom := by
  have h₁ : LegsComm (sqVPaste (F.χNat (𝟙 MC.tensorUnit.unit) x).symm
      (F.mapSquare (A.unitNat x).symm)) ν.symm γ.inv γ'.inv := by
    have h' := congrArg Iso.inv (Iso.ext h : whiskerLeftIso _ γ' ≪≫ pasteNat _ _ =
      ν ≪≫ whiskerRightIso γ (F.map x))
    rw [mapSquare_symm]
    simpa [LegsComm, pasteNat, sqVPaste] using h'.symm
  have h₂ := overCell_compOver_compOver_iff.2 (legsComm_trianglePaste
    (t := B.actComp (𝟙 a) (𝟙 a) _ _ ≪≫ B.actHomIso (λ_ (𝟙 a)) γ.symm)
    (t' := B.actComp (𝟙 a') (𝟙 a') _ _ ≪≫ B.actHomIso (λ_ (𝟙 a')) γ'.symm)
    (B.legsComm_actNat_sqVPaste f h₁) (overCell_compOver_compOver_iff.1
      (overCell_χNat_actNat F (idNat f).symm (A.unitNat x).symm)))
  rw [← B.actNat_symm, ← B.actNat_symm, ← A.actNat_symm] at h₂
  exact OverCell.inv (t := (B.actNat (idNat f) ν).symm)
    (s := (A.actNat (idNat f) (A.unitNat x)).symm) h₂

/-- The squares at identities are natural. -/
theorem overCell_idSquare_natural {b b' : C} {p : a ⟶ a'} {p' : b ⟶ b'} {f : a ⟶ b} {f' : a' ⟶ b'}
    (σ : p ≫ f' ≅ f ≫ p') (x : m ⟶ m') :
    F.OverCell (F.compOver (F.χNat p x) (idSquare F f' m'))
      (F.compOver (idSquare F f m) (F.χNat p' x)) (B.actNat σ (idNat (F.map x))).hom
      (A.actNat σ (idNat x)).hom := by
  have h := ((overCell_idSquare_χNat F f' m').whiskerLeft (F.χNat p x)).comp
    ((overCell_χNat_actNat F σ (idNat x)).comp ((OverCell.inv
      (t := (B.actHomIso (Iso.refl f) (F.mapId m)).symm) (s := Iso.refl _)
      (overCell_idSquare_χNat F f m)).whiskerRight (F.χNat p' x)))
  refine h.of_eq ?_ (congrArg F.map₂ (by simp))
  have e : B.actHom p (F.map x) ◁ (B.actHomIso (Iso.refl f') (F.mapId m')).inv ≫
      (B.actNat σ (F.mapSquare (idNat x))).hom = (B.actNat σ (idNat (F.map x))).hom ≫
        (B.actHomIso (Iso.refl f) (F.mapId m)).inv ▷ B.actHom p' (F.map x) :=
    ModuleTwoFunctor.actNat_natural B.toActionData (SymBicatComp.aux2_id σ)
      (SymBicatComp.aux2_mapId F.toPseudofunctor x)
  rw [reassoc_of% e]
  simp

/-- The naturality of the middle triangles, solved for one of them. -/
theorem mu_inv_natural (f : a ⟶ a') (x : m ⟶ m') :
    (α_ _ _ _).inv ≫ (A.assocNat f (𝟙 MC.tensorUnit.unit) x).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (A.actNat (idNat f) (A.unitNat x)).hom ≫ (α_ _ _ _).inv ≫
      (A.mu a m).inv ▷ _ ≫ (A.actNat (MC.tensorUnit.rNat f) (idNat x)).inv =
    A.actHom (MC.tensorHom f (𝟙 MC.tensorUnit.unit)) x ◁ (A.mu a' m').inv := by
  have h := A.mu_naturality f x
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  rw [← cancel_epi (A.actHom (MC.tensorHom f (𝟙 MC.tensorUnit.unit)) x ◁ (A.mu a' m').hom)]
  rw [reassoc_of% h]
  simp

variable (F) in
/-- The components of `χ` are equivalences. -/
theorem isEquivalence_χApp (c : C) (m : M) : Bicategory.IsEquivalence (F.χApp c m) := by
  obtain ⟨e, he⟩ := F.χ_isEquivalence (c, m)
  have he' : e.hom = F.χApp c m := he
  exact ⟨e.inv, ⟨e.unit ≪≫ whiskerRightIso (eqToIso he') e.inv⟩,
    ⟨whiskerLeftIso e.inv (eqToIso he'.symm) ≪≫ e.counit⟩⟩

variable {ω : ∀ a b m, F.AssocCell a b m}

/-- The unit equation moves along a 1-morphism at which the unit cells are natural. -/
theorem UnitAt.of_natural (hn : AssocNatural ω) (f : a ⟶ a')
    (h : B.actHom (𝟙 MC.tensorUnit.unit) (F.map x) ◁ γ'.hom ≫
        (pasteNat (F.χNat (𝟙 MC.tensorUnit.unit) x) (F.mapSquare (A.unitNat x))).hom =
      (B.unitNat (F.map x)).hom ≫ γ.hom ▷ F.map x)
    (he : Bicategory.IsEquivalence (B.actHom (MC.tensorHom f (𝟙 MC.tensorUnit.unit)) (F.map x)))
    (ha : UnitAt ω γ a) : UnitAt ω γ' a' := by
  have h₁ := OverCell.associator_inv (F.χNat (MC.tensorHom f (𝟙 MC.tensorUnit.unit)) x)
    (ω a' MC.tensorUnit.unit m').symm (actTriangle F a' γ')
  have h₂ := (hn f (𝟙 MC.tensorUnit.unit) x).whiskerRight (actTriangle F a' γ')
  have h₃ := OverCell.associator_hom (ω a MC.tensorUnit.unit m).symm
    (actOver F f (F.χNat (𝟙 MC.tensorUnit.unit) x)) (actTriangle F a' γ')
  have h₄ := (overCell_actTriangle f h).whiskerLeft (ω a MC.tensorUnit.unit m).symm
  have h₅ := OverCell.associator_inv (ω a MC.tensorUnit.unit m).symm (actTriangle F a γ)
    (F.χNat f x)
  have h₆ := OverCell.whiskerRight ha (F.χNat f x)
  have h₇ := OverCell.inv (overCell_idSquare_natural (F := F) (MC.tensorUnit.rNat f) x)
  have e := h₁.comp (h₂.comp (h₃.comp (h₄.comp (h₅.comp (h₆.comp h₇)))))
  refine OverCell.cancel_left he (P := F.χNat (MC.tensorHom f (𝟙 MC.tensorUnit.unit)) x) ?_
  rw [← mu_inv_natural, ← mu_inv_natural]
  exact e

/-- The naturality of the middle triangles, solved for the square of the unit. -/
theorem whiskerLeft_actNat_unitNat (f : a ⟶ a') (x : m ⟶ m') :
    (α_ _ _ _).inv ≫ (A.assocNat f (𝟙 MC.tensorUnit.unit) x).inv ▷ _ ≫ (α_ _ _ _).hom ≫
      A.actHom (MC.tensorHom f (𝟙 MC.tensorUnit.unit)) x ◁ (A.mu a' m').inv ≫
      (A.actNat (MC.tensorUnit.rNat f) (idNat x)).hom ≫ (A.mu a m).hom ▷ _ ≫ (α_ _ _ _).hom =
    A.assocApp a MC.tensorUnit.unit m ◁ (A.actNat (idNat f) (A.unitNat x)).hom := by
  rw [← mu_inv_natural]
  simp

/-- Unit cells that satisfy the unit equation at the unit are natural. -/
theorem UnitAt.natural (hn : AssocNatural ω) (h : UnitAt ω γ MC.tensorUnit.unit)
    (h' : UnitAt ω γ' MC.tensorUnit.unit) (x : m ⟶ m') :
    B.actHom (𝟙 MC.tensorUnit.unit) (F.map x) ◁ γ'.hom ≫
        (pasteNat (F.χNat (𝟙 MC.tensorUnit.unit) x) (F.mapSquare (A.unitNat x))).hom =
      (B.unitNat (F.map x)).hom ≫ γ.hom ▷ F.map x := by
  let I := MC.tensorUnit.unit
  let τ := whiskerLeftIso (B.actHom (𝟙 I) (F.map x)) γ' ≪≫
    pasteNat (F.χNat (𝟙 I) x) (F.mapSquare (A.unitNat x))
  let ν := τ ≪≫ (whiskerRightIso γ (F.map x)).symm
  have hν : τ.hom = ν.hom ≫ (whiskerRightIso γ (F.map x)).hom :=
    ((Iso.eq_comp_inv (whiskerRightIso γ (F.map x))).1 rfl).symm
  have h₁ := OverCell.associator_inv (ω I I m).symm
    (actOver F (𝟙 I) (F.χNat (𝟙 I) x)) (actTriangle F I γ')
  have h₂ := (OverCell.inv (hn (𝟙 I) (𝟙 I) x)).whiskerRight (actTriangle F I γ')
  have h₃ := OverCell.associator_hom (F.χNat (MC.tensorHom (𝟙 I) (𝟙 I)) x)
    (ω I I m').symm (actTriangle F I γ')
  have h₄ := OverCell.whiskerLeft (F.χNat (MC.tensorHom (𝟙 I) (𝟙 I)) x) h'
  have h₅ := overCell_idSquare_natural (F := F) (MC.tensorUnit.rNat (𝟙 I)) x
  have h₆ := (OverCell.inv (t := (B.mu I (F.obj m)).symm) (s := (A.mu I m).symm) h).whiskerRight
    (F.χNat (𝟙 I) x)
  have h₇ := OverCell.associator_hom (ω I I m).symm (actTriangle F I γ) (F.χNat (𝟙 I) x)
  have e := h₁.comp (h₂.comp (h₃.comp (h₄.comp (h₅.comp (h₆.comp h₇)))))
  have e' := OverCell.cancel_left (B.isEquivalence_assocApp I I (F.obj m))
    (e.of_eq (whiskerLeft_actNat_unitNat (𝟙 I) (F.map x))
      (congrArg F.map₂ (whiskerLeft_actNat_unitNat (𝟙 I) x)))
  have eν := (F.existsUnique_underCell (isEquivalence_χApp F I m') _ _ _).unique
    (overCell_actTriangle (𝟙 I) hν) e'
  refine hν.trans (congrArg (fun t => t ≫ _) (B.map₂_unit_injective ?_))
  rw [← B.actBy_mapSquare, ← B.actBy_mapSquare] at eν
  exact (cancel_mono ((B.actBy I).mapComp _ _).hom).1
    ((cancel_epi ((B.actBy I).mapComp _ _).inv).1 eν)

end FurtherProofs.EmergentFermions
