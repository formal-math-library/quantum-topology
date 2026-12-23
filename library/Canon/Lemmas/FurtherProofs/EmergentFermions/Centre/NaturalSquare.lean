/-
Naturality squares of half-braidings of module endofunctors, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorCell
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorMonoidalityCore
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SplitIso

/-!
# Naturality squares of a half-braiding at an object

The squares of a half-braiding `h` of a module endofunctor `a` at 1-morphisms `u` give, at an
object, squares between the image of `u` under `a` and `u` at the image of the object. They are
compatible with 2-morphisms and with composition. So the square at a monoidality cell, which splits
a 1-morphism into two factors, is pasted from those at the factors.

* `FurtherProofs.EmergentFermions.natSquare`: the square at `u`.
* `FurtherProofs.EmergentFermions.rightSquare`, `FurtherProofs.EmergentFermions.leftSquare`:
  the squares at `u ⊗ 𝟙` and at `𝟙 ⊗ u`.
* `FurtherProofs.EmergentFermions.natSquare_split`: the square at a split 1-morphism.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Commuting 2-cells between legs are read along 2-cells that commute with the squares. -/
theorem legsComm_of_reads {p p' q q' : Q} {x : p ⟶ q} {x' : p' ⟶ q'} {u u₂ v v₂ : p ⟶ p'}
    {u' u₂' v' v₂' : q ⟶ q'} {n : u ≫ x' ≅ x ≫ u'} {m : v ≫ x' ≅ x ≫ v'}
    {n₂ : u₂ ≫ x' ≅ x ≫ u₂'} {m₂ : v₂ ≫ x' ≅ x ≫ v₂'} {s : u ⟶ v} {s' : u' ⟶ v'}
    {t : u₂ ⟶ v₂} {t' : u₂' ⟶ v₂'} (e : u ≅ u₂) (e' : u' ≅ u₂') (d : v ≅ v₂) (d' : v' ≅ v₂')
    (h : LegsComm n m s s') (hn : LegsComm n n₂ e.hom e'.hom) (hm : LegsComm m m₂ d.hom d'.hom)
    (hs : Reads s e d t) (hs' : Reads s' e' d' t') : LegsComm n₂ m₂ t t' :=
  ((hn.inv _ _).comp (h.comp hm)).of_eq ((Iso.inv_comp_eq _).2 hs) ((Iso.inv_comp_eq _).2 hs')

/-- An isomorphism between two 1-morphisms as a square with identity legs. -/
abbrev isoSquare {p q : Q} {f g : p ⟶ q} (r : f ≅ g) : 𝟙 p ≫ f ≅ g ≫ 𝟙 q :=
  λ_ f ≪≫ r ≪≫ (ρ_ g).symm

/-- A square between trivial legs, as a square between identities. -/
theorem core_isoSquare {p q : Q} {H H' : p ⟶ q} {L J : p ⟶ p} {E : q ⟶ q} (l : L ≅ J)
    (j : J ≅ 𝟙 p) (e : E ≅ 𝟙 q) (N : L ≫ H' ≅ H ≫ E) {i : J ⟶ J} (hi : i = 𝟙 J) :
    LegsComm (whiskerRightIso l.symm H' ≪≫ N ≪≫ whiskerLeftIso H e)
      (isoSquare ((λ_ H').symm ≪≫ whiskerRightIso (l ≪≫ j).symm H' ≪≫ N ≪≫
        whiskerLeftIso H (e ≪≫ Iso.refl _) ≪≫ ρ_ H)) (i ≫ j.hom) (𝟙 _) := by
  simp [LegsComm, hi]

/-- The second of two squares pasted along ends may be exchanged. -/
theorem legsComm_sqVPaste_right {o₀ o₁ o₂ q₀ q₁ q₂ : Q} {x : o₀ ⟶ q₀} {y : o₁ ⟶ q₁}
    {z : o₂ ⟶ q₂} {u : o₀ ⟶ o₁} {u' : q₀ ⟶ q₁} {v v₂ : o₁ ⟶ o₂} {v' v₂' : q₁ ⟶ q₂}
    {s : v ⟶ v₂} {t : v' ⟶ v₂'} (n : u ≫ y ≅ x ≫ u') {m : v ≫ z ≅ y ≫ v'}
    {m₂ : v₂ ≫ z ≅ y ≫ v₂'} (h : LegsComm m m₂ s t) :
    LegsComm (sqVPaste n m) (sqVPaste n m₂) (u ◁ s) (u' ◁ t) := by
  simpa using (LegsComm.refl n).sqVPaste h

/-- Three squares with identity squares between them, against one square between identity
squares. -/
theorem core_dropUnits {o₀ o₁ o₂ q₀ q₁ q₂ : Q} {f : o₀ ⟶ o₁} {g : o₁ ⟶ o₂} {f' : q₀ ⟶ q₁}
    {g' : q₁ ⟶ q₂} {F : o₀ ⟶ o₂} {F' : q₀ ⟶ q₂} {H₁ H₂ : o₀ ⟶ q₀} {H₃ H₄ : o₁ ⟶ q₁}
    {H₅ H₆ : o₂ ⟶ q₂} {r₁ : H₂ ≅ H₁} {r₂ : H₄ ≅ H₃} {r₃ : H₅ ≅ H₆} {X : f ≫ H₃ ≅ H₁ ≫ f'}
    {Y : g ≫ H₅ ≅ H₄ ≫ g'} {e : F ≅ f ≫ g} {e' : F' ≅ f' ≫ g'} {N : F ≫ H₆ ≅ H₂ ≫ F'}
    (h : LegsComm (sqVPaste X (sqVPaste (isoSquare r₂) Y))
      (sqVPaste (isoSquare r₁) (sqVPaste (whiskerRightIso e.symm H₆ ≪≫ N ≪≫ whiskerLeftIso H₂ e')
        (isoSquare r₃)))
      (passTensorCellIso f g).inv (passTensorCellIso f' g').inv) :
    N.inv = H₂ ◁ e'.hom ≫ r₁.hom ▷ (f' ≫ g') ≫ (α_ H₁ f' g').inv ≫ X.inv ▷ g' ≫
      (α_ f H₃ g').hom ≫ f ◁ (r₂.inv ▷ g' ≫ Y.inv ≫ g ◁ r₃.hom) ≫ (α_ f g H₆).inv ≫
        e.inv ▷ H₆ := by
  have h₁ : (f ≫ g) ◁ r₃.hom ≫ (whiskerRightIso e.symm H₆ ≪≫ N ≪≫ whiskerLeftIso H₂ e').hom ≫
        r₁.hom ▷ (f' ≫ g') =
      (α_ f g H₅).hom ≫ f ◁ (Y.hom ≫ r₂.hom ▷ g') ≫ (α_ f H₃ g').inv ≫ X.hom ▷ g' ≫
        (α_ H₁ f' g').hom := by
    generalize whiskerRightIso e.symm H₆ ≪≫ N ≪≫ whiskerLeftIso H₂ e' = S at h
    unfold LegsComm at h
    calc
      _ = 𝟙 _ ⊗≫ ((passTensorCellIso f g).inv ▷ H₅ ≫
            (sqVPaste (isoSquare r₁) (sqVPaste S (isoSquare r₃))).hom) ⊗≫ 𝟙 _ := by
        simp only [sqVPaste, passTensorCellIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
          Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
        bicategory
      _ = _ := by
        rw [h]
        simp only [sqVPaste, passTensorCellIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
          Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
        bicategory
  have h₂ : N = whiskerRightIso e H₆ ≪≫ α_ f g H₆ ≪≫ whiskerLeftIso f (whiskerLeftIso g r₃.symm ≪≫
      Y ≪≫ whiskerRightIso r₂ g') ≪≫ (α_ f H₃ g').symm ≪≫ whiskerRightIso X g' ≪≫ α_ H₁ f' g' ≪≫
        whiskerRightIso r₁.symm (f' ≫ g') ≪≫ whiskerLeftIso H₂ e'.symm := by
    ext
    trans e.hom ▷ H₆ ≫ (f ≫ g) ◁ r₃.inv ≫ ((f ≫ g) ◁ r₃.hom ≫ (whiskerRightIso e.symm H₆ ≪≫ N ≪≫
        whiskerLeftIso H₂ e').hom ≫ r₁.hom ▷ (f' ≫ g')) ≫ r₁.inv ▷ (f' ≫ g') ≫ H₂ ◁ e'.inv
    · simp
    · rw [h₁]
      simp
  rw [h₂]
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b : LinearModuleEnd k A}

section Families

variable {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a}
  (n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h) {Z Z' : LinearModuleEnd k A}

/-- The naturality square of a half-braiding at an object. -/
def natSquare (u : Z ⟶ Z') (m : M) :
    a.1.map (u.hom.trans.app m) ≫ (h Z').hom.trans.app m ≅
      (h Z).hom.trans.app m ≫ u.hom.trans.app (a.1.obj m) :=
  whiskerRightIso (readLeft k A a u m).symm _ ≪≫ cellIso k A (n u) m ≪≫
    whiskerLeftIso _ (readRight k A u a m)

/-- The naturality square of a half-braiding at `u ⊗ 𝟙`. -/
def rightSquare (u : Z ⟶ Z') (Y : LinearModuleEnd k A) (m : M) :
    a.1.map (u.hom.trans.app (Y.1.obj m)) ≫
        (h ((OppEnd.monoidal k A).tensorObj Z' Y)).hom.trans.app m ≅
      (h ((OppEnd.monoidal k A).tensorObj Z Y)).hom.trans.app m ≫
        u.hom.trans.app (Y.1.obj (a.1.obj m)) :=
  whiskerRightIso (a.1.toPseudofunctor.map₂Iso (readRight k A u Y m)).symm _ ≪≫
    natSquare k A n ((OppEnd.monoidal k A).tensorHom u (𝟙 Y)) m ≪≫
      whiskerLeftIso _ (readRight k A u Y (a.1.obj m))

/-- The naturality square of a half-braiding at `𝟙 ⊗ u`. -/
def leftSquare (X : LinearModuleEnd k A) (u : Z ⟶ Z') (m : M) :
    a.1.map (X.1.map (u.hom.trans.app m)) ≫
        (h ((OppEnd.monoidal k A).tensorObj X Z')).hom.trans.app m ≅
      (h ((OppEnd.monoidal k A).tensorObj X Z)).hom.trans.app m ≫
        X.1.map (u.hom.trans.app (a.1.obj m)) :=
  whiskerRightIso (a.1.toPseudofunctor.map₂Iso (readLeft k A X u m)).symm _ ≪≫
    natSquare k A n ((OppEnd.monoidal k A).tensorHom (𝟙 X) u) m ≪≫
      whiskerLeftIso _ (readLeft k A X u (a.1.obj m))

/-- The naturality square commutes with the readings of its legs. -/
theorem legsComm_natSquare (u : Z ⟶ Z') (m : M) :
    LegsComm (cellIso k A (n u) m) (natSquare k A n u m) (readLeft k A a u m).hom
      (readRight k A u a m).hom :=
  core_legsConj _ _ _

/-- The naturality square at an associator regroups three factors. -/
theorem natSquare_assoc (X Y Z : LinearModuleEnd k A) (m : M) :
    LegsComm (natSquare k A n ((OppEnd.monoidal k A).assocApp X Y Z) m)
      (isoSquare (regroupIso k A n X Y Z m))
      (a.1.toPseudofunctor.map₂Iso (readAssoc k A X Y Z m) ≪≫ a.1.mapId _).hom (𝟙 _) :=
  core_isoSquare (Q := M) _ _ _ _ (a.1.map₂_id _)

end Families

variable (h : TwoHalfBraiding (OppEnd.monoidal k A) a) {Z Z' Z'' : LinearModuleEnd k A}

/-- 2-morphisms commute with the naturality squares. -/
theorem natSquare_map₂ {u v : Z ⟶ Z'} (η : u ⟶ v) (m : M) :
    LegsComm (natSquare k A h.squares u m) (natSquare k A h.squares v m)
      (a.1.map₂ (cellApp k A η m)) (cellApp k A η (a.1.obj m)) :=
  legsComm_of_reads (Q := M) (readLeft k A a u m) (readRight k A u a m) (readLeft k A a v m)
    (readRight k A v a m) (n := cellIso k A (h.squares u) m) (m := cellIso k A (h.squares v) m)
    (congrArg (fun z => cellApp k A z m) (h.braid.naturality_naturality η))
    (legsComm_natSquare k A h.squares u m) (legsComm_natSquare k A h.squares v m)
    (reads_leftMap₂ k A η a m) (reads_rightMap₂ k A η a m)

/-- The naturality square of a composite. -/
theorem natSquare_comp (u : Z ⟶ Z') (v : Z' ⟶ Z'') (m : M) :
    LegsComm (natSquare k A h.squares (u ≫ v) m)
      (sqVPaste (natSquare k A h.squares u m) (natSquare k A h.squares v m))
      (a.1.mapComp (u.hom.trans.app m) (v.hom.trans.app m)).hom (𝟙 _) :=
  legsComm_of_reads (Q := M) (readLeft k A a (u ≫ v) m) (readRight k A (u ≫ v) a m)
    (readComp (readLeft k A a u m) (readLeft k A a v m))
    (readComp (readRight k A u a m) (readRight k A v a m))
    (n := cellIso k A (h.squares (u ≫ v)) m)
    (m := sqVPaste (cellIso k A (h.squares u) m) (cellIso k A (h.squares v) m))
    (congrArg (fun z => cellApp k A z m) (h.braid.naturality_comp u v).symm)
    (legsComm_natSquare k A h.squares (u ≫ v) m)
    ((legsComm_natSquare k A h.squares u m).sqVPaste (legsComm_natSquare k A h.squares v m))
    (reads_leftComp k A a u v m) (reads_rightComp k A u v a m)

/-- The naturality square of a composite of three. -/
theorem natSquare_comp₃ {Z₀ Z₁ Z₂ Z₃ : LinearModuleEnd k A} (u : Z₀ ⟶ Z₁) (v : Z₁ ⟶ Z₂)
    (w : Z₂ ⟶ Z₃) (m : M) :
    LegsComm (natSquare k A h.squares (u ≫ v ≫ w) m)
      (sqVPaste (natSquare k A h.squares u m) (sqVPaste (natSquare k A h.squares v m)
        (natSquare k A h.squares w m)))
      (a.1.mapComp _ _ ≪≫ whiskerLeftIso _ (a.1.mapComp _ _)).hom (Iso.refl _).hom :=
  ((natSquare_comp k A h u (v ≫ w) m).comp (legsComm_sqVPaste_right (Q := M) _
    (natSquare_comp k A h v w m))).of_eq rfl
      ((Category.id_comp _).trans (Bicategory.whiskerLeft_id _ _))

/-- **The naturality square at a split 1-morphism** from those at its factors. -/
theorem natSquare_split {g : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b}
    (R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator g X Y)
    (X Y : LinearModuleEnd k A) (m : M) :
    (natSquare k A h.squares (g ((OppEnd.monoidal k A).tensorObj X Y)) m).inv =
      _ ◁ (splitIso k A (R X Y) (a.1.obj m)).hom ≫
        (regroupIso k A h.squares b X Y m).hom ▷ _ ≫ (α_ _ _ _).inv ≫
        (rightSquare k A h.squares (g X) Y m).inv ▷ _ ≫ (α_ _ _ _).hom ≫
        _ ◁ ((regroupIso k A h.squares X b Y m).inv ▷ _ ≫
          (leftSquare k A h.squares X (g Y) m).inv ≫ _ ◁ (regroupIso k A h.squares X Y b m).hom) ≫
        (α_ _ _ _).inv ≫
        (a.1.toPseudofunctor.map₂Iso (splitIso k A (R X Y) m) ≪≫ a.1.mapComp _ _).inv ▷ _ := by
  let S := (OppEnd.monoidal k A).toTensorAssociator
  have h₁ := ((natSquare_comp₃ k A h (S.tensorHom (g X) (𝟙 Y)) (S.assocApp X b Y)
    (S.tensorHom (𝟙 X) (g Y)) m).inv _ _).comp ((natSquare_map₂ k A h (R X Y).inv m).comp
      (natSquare_comp₃ k A h (S.assocApp b X Y) (g (S.tensorObj X Y)) (S.assocApp X Y b) m))
  have hs := core_imageThree a.1.toPseudofunctor (Reads.inv (η := cellIso k A (R X Y) m)
    (η' := passTensorCellIso _ _) (reads_splitIso k A (R X Y) m))
  have hs' := Reads.inv (η := cellIso k A (R X Y) (a.1.obj m))
    (η' := passTensorCellIso _ _) (reads_splitIso k A (R X Y) (a.1.obj m))
  have hn := (core_legsConj (Q := M) (a.1.toPseudofunctor.map₂Iso (readRight k A (g X) Y m))
    (readRight k A (g X) Y (a.1.obj m))
    (natSquare k A h.squares (S.tensorHom (g X) (𝟙 Y)) m)).sqVPaste
    ((natSquare_assoc k A h.squares X b Y m).sqVPaste (core_legsConj (Q := M)
      (a.1.toPseudofunctor.map₂Iso (readLeft k A X (g Y) m)) (readLeft k A X (g Y) (a.1.obj m))
      (natSquare k A h.squares (S.tensorHom (𝟙 X) (g Y)) m)))
  have hm := (natSquare_assoc k A h.squares b X Y m).sqVPaste ((core_legsConj (Q := M)
    (a.1.toPseudofunctor.map₂Iso (splitIso k A (R X Y) m) ≪≫ a.1.mapComp _ _)
    (splitIso k A (R X Y) (a.1.obj m)) (natSquare k A h.squares (g (S.tensorObj X Y)) m)).sqVPaste
      (natSquare_assoc k A h.squares X Y b m))
  refine core_dropUnits (Q := M) (legsComm_of_reads (Q := M) (readComp _ (readComp _ _))
    (readComp (readRight k A (g X) Y (a.1.obj m))
      (readComp (Iso.refl _) (readLeft k A X (g Y) (a.1.obj m))))
    (readComp _ (readComp _ _)) (readComp (Iso.refl _) (readComp _ (Iso.refl _))) h₁ hn hm ?_ ?_)
  · exact hs.of_eq (Category.assoc _ _ _) rfl
  · exact hs'.of_eq ((Category.id_comp _).trans (Category.comp_id _)) rfl

end FurtherProofs.EmergentFermions

end
