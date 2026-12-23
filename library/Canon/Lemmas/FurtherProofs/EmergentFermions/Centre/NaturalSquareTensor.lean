/-
Naturality squares of half-braidings at composite half-braidings.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.AssocSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquareSplit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnderSquare

/-!
# Naturality squares at composite half-braidings

A composite half-braiding is composed of two half-braidings, each tensored with an identity, and of
three associators. At an object the naturality square of a half-braiding at the composite is
therefore pasted from its squares at the two factors and from comparisons of bracketings.

* `FurtherProofs.EmergentFermions.natSquare_eq_underComp`,
  `FurtherProofs.EmergentFermions.natSquare_eq_underUnit`: composites and associators.
* `FurtherProofs.EmergentFermions.natSquare_tensorFamily`: composite half-braidings.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {D : Type u₂} [Bicategory.{w₂, v₂} D] {G : P ⥤ᵖ D}
  {X Y Z : P} {x y z : D} {h h₀ : G.obj X ⟶ x} {h' h₀' : G.obj Y ⟶ y} {h'' : G.obj Z ⟶ z}

/-- A square over a composite that is pasted from two squares. -/
theorem core_eq_underComp {u : X ⟶ Y} {v : Y ⟶ Z} {u' : x ⟶ y} {v' : y ⟶ z}
    {N : G.map u ≫ h' ≅ h ≫ u'} {M : G.map v ≫ h'' ≅ h' ≫ v'}
    {K : G.map (u ≫ v) ≫ h'' ≅ h ≫ u' ≫ v'}
    (H : LegsComm K (sqVPaste N M) (G.mapComp u v).hom (𝟙 _)) : K = underComp G N M := by
  ext
  unfold LegsComm at H
  simpa [underComp] using H.symm

/-- A square over an identity that is a comparison. -/
theorem core_eq_underUnit {r : h ≅ h₀} {K : G.map (𝟙 X) ≫ h ≅ h₀ ≫ 𝟙 x} {i : 𝟙 X ≅ 𝟙 X}
    (hi : i.hom = 𝟙 _)
    (H : LegsComm K (isoSquare r) (G.map₂Iso i ≪≫ G.mapId X).hom (𝟙 _)) : K = underUnit G r := by
  ext
  unfold LegsComm at H
  rw [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, hi, PrelaxFunctor.map₂_id, Category.id_comp,
    Bicategory.whiskerLeft_id, Category.comp_id] at H
  rw [← H]
  simp [underUnit, isoSquare]

/-- The inverse of an identity square is a comparison. -/
theorem core_legsComm_idNat (f : x ⟶ y) :
    LegsComm (idNat f).symm (isoSquare (Iso.refl f)) (Iso.refl (𝟙 x)).hom (Iso.refl (𝟙 y)).hom := by
  simp [LegsComm, idNat, isoSquare]

/-- A comparison commutes with identities. -/
theorem core_legsComm_underUnit {H H' : G.obj X ⟶ x} {r : H ≅ H'}
    {n : G.map (𝟙 X) ≫ H ≅ H' ≫ 𝟙 x} (hn : n = underUnit G r) :
    LegsComm n (underUnit G r) (G.map₂ (𝟙 (𝟙 X))) (𝟙 (𝟙 x)) := by
  subst hn
  rw [G.map₂_id]
  exact LegsComm.refl _

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b c : LinearModuleEnd k A} (h : TwoHalfBraiding (OppEnd.monoidal k A) a)

/-- The naturality square at a composite. -/
theorem natSquare_eq_underComp {Z Z' Z'' : LinearModuleEnd k A} (u : Z ⟶ Z') (v : Z' ⟶ Z'')
    (m : M) :
    natSquare k A h.squares (u ≫ v) m = underComp (P := M) (D := M) a.1.toPseudofunctor
      (natSquare k A h.squares u m) (natSquare k A h.squares v m) :=
  core_eq_underComp (P := M) (D := M) (natSquare_comp k A h u v m)

/-- The naturality square at an associator. -/
theorem natSquare_eq_underUnit (X Y Z : LinearModuleEnd k A) (m : M) :
    natSquare k A h.squares ((OppEnd.monoidal k A).assocApp X Y Z) m =
      underUnit (P := M) (D := M) a.1.toPseudofunctor (regroupIso k A h.squares X Y Z m) :=
  core_eq_underUnit (P := M) (D := M) (i := readAssoc k A X Y Z m) rfl
    (natSquare_assoc k A h.squares X Y Z m)

/-- The naturality square at an identity. -/
theorem natSquare_id (Z : LinearModuleEnd k A) (m : M) :
    natSquare k A h.squares (𝟙 Z) m = underUnit (P := M) (D := M) a.1.toPseudofunctor
      (Iso.refl ((h.app Z).hom.trans.app m)) := by
  have h₁ : LegsComm (natSquare k A h.squares (𝟙 Z) m) (isoSquare (Iso.refl _))
      (a.1.mapId (Z.1.obj m)).hom (𝟙 _) :=
    legsComm_of_reads (Q := M) (readLeft k A a (𝟙 Z) m) (readRight k A (𝟙 Z) a m) (Iso.refl _)
      (Iso.refl _) (n := cellIso k A (h.squares (𝟙 Z)) m)
      (m := cellIso k A (idNat (h.app Z)).symm m)
      (congrArg (fun z => cellApp k A z m) (legsComm_squares_id h Z))
      (legsComm_natSquare k A h.squares (𝟙 Z) m) (core_legsComm_idNat (D := M) _)
      ((Category.comp_id _).trans (cellApp_tensorIdIso k A a Z m))
      ((Category.comp_id _).trans ((cellApp_tensorIdIso k A Z a m).trans
        ((core_unitRead (D := M) _).symm.trans (Category.comp_id _).symm)))
  exact core_eq_underUnit (P := M) (D := M) (i := Iso.refl _) rfl
    (h₁.of_eq ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (a.1.map₂_id _).symm)) rfl)

/-- The naturality square at an inverse associator. -/
theorem legsComm_natSquare_assocInv (X Y Z : LinearModuleEnd k A) (m : M) :
    LegsComm (natSquare k A h.squares ((OppEnd.monoidal k A).assocInvApp X Y Z) m)
      (underUnit (P := M) (D := M) a.1.toPseudofunctor (regroupIso k A h.squares X Y Z m).symm)
      (a.1.map₂ (readAssocInv k A X Y Z m).hom) (readAssocInv k A X Y Z (a.1.obj m)).hom := by
  have h₁ := natSquare_map₂ k A h ((tensorAssociator k A).assocUnitIso X Y Z).hom m
  rw [natSquare_id, natSquare_eq_underComp] at h₁
  have h₂ := natSquare_eq_underUnit k A h X Y Z m
  exact legsComm_underUnit_symm (P := M) (D := M) (i := readAssoc k A X Y Z m)
    (i' := readAssoc k A X Y Z (a.1.obj m))
    (u := cellIso k A ((tensorAssociator k A).assocUnitIso X Y Z) m)
    (u' := cellIso k A ((tensorAssociator k A).assocUnitIso X Y Z) (a.1.obj m)) rfl rfl
    (h₂ ▸ h₁)

/-- **The naturality square at a composite half-braiding**, from those at the factors. -/
theorem natSquare_tensorFamily (g : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b)
    (l : BraidFamily (OppEnd.monoidal k A).toTensorAssociator c) (X : LinearModuleEnd k A) (m : M) :
    LegsComm (natSquare k A h.squares (tensorFamily g l X) m)
      (Bicategory.conjSquare (underComp (P := M) (D := M) a.1.toPseudofunctor
          (leftSquare k A h.squares b (l X) m)
          (Bicategory.conjSquare (rightSquare k A h.squares (g X) c m)
            (regroupIso k A h.squares b X c m).symm (regroupIso k A h.squares X b c m).symm))
        (regroupIso k A h.squares b c X m) (Iso.refl _))
      (a.1.map₂ (readTensorFamily k A g l X m).hom)
      (readTensorFamily k A g l X (a.1.obj m)).hom := by
  let S := tensorAssociator k A
  have e : natSquare k A h.squares (tensorFamily g l X) m = underComp (P := M) (D := M)
      a.1.toPseudofunctor (natSquare k A h.squares (S.assocApp b c X) m)
      (underComp (P := M) (D := M) a.1.toPseudofunctor
        (natSquare k A h.squares (S.tensorHom (𝟙 b) (l X)) m)
        (underComp (P := M) (D := M) a.1.toPseudofunctor
          (natSquare k A h.squares (S.assocInvApp b X c) m)
          (underComp (P := M) (D := M) a.1.toPseudofunctor
            (natSquare k A h.squares (S.tensorHom (g X) (𝟙 c)) m)
            (natSquare k A h.squares (S.assocApp X b c) m)))) :=
    (natSquare_eq_underComp k A h _ _ m).trans (congrArg (underComp (P := M) (D := M) _ _)
      ((natSquare_eq_underComp k A h _ _ m).trans (congrArg (underComp (P := M) (D := M) _ _)
        ((natSquare_eq_underComp k A h _ _ m).trans (congrArg (underComp (P := M) (D := M) _ _)
          (natSquare_eq_underComp k A h _ _ m))))))
  rw [e]
  have ha : ∀ X Y Z : LinearModuleEnd k A, LegsComm
      (natSquare k A h.squares (S.assocApp X Y Z) m)
      (underUnit (P := M) (D := M) a.1.toPseudofunctor (regroupIso k A h.squares X Y Z m))
      (a.1.map₂ (readAssoc k A X Y Z m).hom) (readAssoc k A X Y Z (a.1.obj m)).hom :=
    fun X Y Z => core_legsComm_underUnit (P := M) (D := M) (natSquare_eq_underUnit k A h X Y Z m)
  exact underComp_five (P := M) (D := M) (ha b c X)
    (core_legsConj (Q := M) (a.1.toPseudofunctor.map₂Iso (readLeft k A b (l X) m)) _ _)
    (legsComm_natSquare_assocInv k A h b X c m)
    (core_legsConj (Q := M) (a.1.toPseudofunctor.map₂Iso (readRight k A (g X) c m)) _ _)
    (ha X b c)

end FurtherProofs.EmergentFermions

end
