/-
The cells over the identity at the actions of the objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.LiftSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.RestBack

/-!
# Cells over the identity at the actions

Let `X` be a half-braided object among the endofunctors over the endofunctors of a module
2-category. The identity is an equivalence from the endofunctor that the restored half-braiding
gives back to `X`. The half-braiding of `X` at the action of an object, seen as an exchange, is a
cell over it. These cells are natural in the acting object.

* `FurtherProofs.EmergentFermions.restBackCell`: the cell at the action of an object.
* `FurtherProofs.EmergentFermions.squareAt_restBackCell`: its square at an object of the module.
* `FurtherProofs.EmergentFermions.restBackCell_natural`: the cells are natural.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory (pasteNat)
open FarTopology.Fusion.OppEnd (readLeft readRight)
open HigherFusion.ModuleTwoFunctor (preWhiskerIdIso postWhiskerIdIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {Q : Type u₂} [Bicategory.{w₂, v₂} Q] (F : D ⥤ᵖ Q)

/-- A turned square, inverted along other splittings. -/
theorem core_turnSplit_legs {o p p' q q' r : Q} {s : o ⟶ p} {B₁ : p ⟶ r} {p₁ : p ⟶ p'}
    {q₁ q₂ : p' ⟶ r} {B₂ : o ⟶ q} {g g₂ : o ⟶ q'} {r₁ : q' ⟶ q} {b : q ⟶ r} (σ₁ : B₁ ≅ p₁ ≫ q₁)
    (σ₂ : B₂ ≅ g ≫ r₁) (i : q₁ ≅ q₂) (j : g ≅ g₂) (N : g₂ ≫ r₁ ≫ b ≅ (s ≫ p₁) ≫ q₂) :
    LegsComm (invertSquare (Bicategory.conjSquare (turnSplit (σ₁ ≪≫ whiskerLeftIso p₁ i) N
      (σ₂ ≪≫ whiskerRightIso j r₁)) σ₂ σ₁)) N j.hom i.hom := by
  simp [LegsComm, turnSplit, Bicategory.conjSquare]

section Unit

variable {a b : D} {p q : Q} {u : a ⟶ b} {x : F.obj a ⟶ p} {z : F.obj b ⟶ q} {v : p ⟶ q}

/-- A square after a square that reads as an identity. -/
theorem core_legsUnitBefore {t : a ⟶ a} {t' : p ⟶ p} {S : F.map (t ≫ u) ≫ z ≅ x ≫ t' ≫ v}
    {N : F.map t ≫ x ≅ x ≫ t'} {N₁ : F.map u ≫ z ≅ x ≫ v}
    (h : LegsComm S (sqVPaste N N₁) (F.mapComp t u).hom (𝟙 _)) {i : t ⟶ 𝟙 a} {i' : t' ⟶ 𝟙 p}
    (hi : LegsComm N (whiskerRightIso (F.mapId a) x ≪≫ λ_ _ ≪≫ (ρ_ _).symm) (F.map₂ i) i') :
    LegsComm S N₁ (F.map₂ (i ▷ u ≫ (λ_ u).hom)) (i' ▷ v ≫ (λ_ v).hom) := by
  have h' : LegsComm (sqVPaste (whiskerRightIso (F.mapId a) x ≪≫ λ_ _ ≪≫ (ρ_ _).symm) N₁) N₁
      ((F.mapId a).hom ▷ F.map u ≫ (λ_ _).hom) (λ_ v).hom := by
    simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    calc
      _ = 𝟙 _ ⊗≫ ((F.mapId a).hom ▷ (F.map u ≫ z) ≫ 𝟙 _ ◁ N₁.hom) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  refine ((h.comp (hi.sqVPaste (LegsComm.refl N₁))).comp h').of_eq ?_ (by simp)
  rw [F.map₂_comp, F.map₂_whisker_right, F.map₂_left_unitor]
  simp

/-- A square before a square that reads as an identity. -/
theorem core_legsUnitAfter {t : b ⟶ b} {t' : q ⟶ q} {S : F.map (u ≫ t) ≫ z ≅ x ≫ v ≫ t'}
    {N : F.map t ≫ z ≅ z ≫ t'} {N₁ : F.map u ≫ z ≅ x ≫ v}
    (h : LegsComm S (sqVPaste N₁ N) (F.mapComp u t).hom (𝟙 _)) {i : t ⟶ 𝟙 b} {i' : t' ⟶ 𝟙 q}
    (hi : LegsComm N (whiskerRightIso (F.mapId b) z ≪≫ λ_ _ ≪≫ (ρ_ _).symm) (F.map₂ i) i') :
    LegsComm S N₁ (F.map₂ (u ◁ i ≫ (ρ_ u).hom)) (v ◁ i' ≫ (ρ_ v).hom) := by
  have h' : LegsComm (sqVPaste N₁ (whiskerRightIso (F.mapId b) z ≪≫ λ_ _ ≪≫ (ρ_ _).symm)) N₁
      (F.map u ◁ (F.mapId b).hom ≫ (ρ_ _).hom) (ρ_ v).hom := by
    simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]
    bicategory
  refine ((h.comp ((LegsComm.refl N₁).sqVPaste hi)).comp h').of_eq ?_ (by simp)
  rw [F.map₂_comp, F.map₂_whisker_left, F.map₂_right_unitor]
  simp

end Unit

/-- A 2-morphism between composites with identities. -/
theorem core_unitCell {a b : Q} {t : a ⟶ a} {t' : b ⟶ b} {u u' : a ⟶ b} (i : t ≅ 𝟙 a)
    (e : u' ≅ u) (j : t' ≅ 𝟙 b) :
    (i.hom ▷ u ≫ (λ_ u).hom) ≫ e.inv ≫ (whiskerLeftIso u' j ≪≫ ρ_ u').inv =
      (whiskerRightIso i u ≪≫ λ_ u ≪≫ e.symm ≪≫ (ρ_ u').symm ≪≫ whiskerLeftIso u' j.symm).hom := by
  simp

/-- The image of a composite of three 2-morphisms. -/
theorem core_mapThree {a b : D} {f₀ f₁ f₂ f₃ : a ⟶ b} {x : f₀ ⟶ f₁} {y : f₁ ⟶ f₂} {z : f₂ ⟶ f₃}
    {t : f₀ ⟶ f₃} (h : x ≫ y ≫ z = t) : F.map₂ x ≫ F.map₂ y ≫ F.map₂ z = F.map₂ t := by
  rw [← h, F.map₂_comp, F.map₂_comp]

/-- A 2-morphism between composites with identities, read without the first identity. -/
theorem core_readUnitCell {o p : Q} {s : o ⟶ o} {t t' : p ⟶ p} {x y : o ⟶ p} (r : s ≅ 𝟙 o)
    (l : t ≅ t') (i : t' ≅ 𝟙 p) (β : x ≅ y) :
    whiskerRightIso r.symm x ≪≫ (whiskerRightIso r x ≪≫ λ_ x ≪≫ β ≪≫ (ρ_ y).symm ≪≫
      whiskerLeftIso y (l ≪≫ i).symm) ≪≫ whiskerLeftIso y l =
    λ_ x ≪≫ β ≪≫ (ρ_ y).symm ≪≫ whiskerLeftIso y i.symm := by
  ext
  simp

/-- An isomorphism of squares, next to identities. -/
theorem core_squareUnits {o₁ o₂ p₁ p₂ : Q} {P₁ : o₁ ⟶ o₂} {P : p₁ ⟶ p₂} {x y : o₁ ⟶ p₁}
    {x' y' : o₂ ⟶ p₂} {n : P₁ ≫ x' ≅ x ≫ P} {n₂ : P₁ ≫ y' ≅ y ≫ P} {e : y ≅ x} {e' : y' ≅ x'}
    (h : SquareComm n₂ n e.hom e'.hom) {t : p₁ ⟶ p₁} {t' : p₂ ⟶ p₂} {N : t ≫ P ≅ P ≫ t'}
    {i : t ≅ 𝟙 p₁} {i' : t' ≅ 𝟙 p₂}
    (hN : N.hom ≫ P ◁ i'.hom = i.hom ▷ P ≫ (λ_ P).hom ≫ (ρ_ P).inv) :
    SquareComm (pasteNat (idNat P₁) n) (pasteNat n₂ N.symm)
      (λ_ x ≪≫ e.symm ≪≫ (ρ_ y).symm ≪≫ whiskerLeftIso y i.symm).hom
      (λ_ x' ≪≫ e'.symm ≪≫ (ρ_ y').symm ≪≫ whiskerLeftIso y' i'.symm).hom := by
  have h' : SquareComm (idNat P) N.symm i.inv i'.inv := by
    obtain rfl : N = whiskerRightIso i P ≪≫ λ_ P ≪≫ (ρ_ P).symm ≪≫ whiskerLeftIso P i'.symm := by
      ext
      rw [← cancel_mono (P ◁ i'.hom), hN]
      simp
    simp [SquareComm, idNat]
  exact (SquareComm.leftUnitor_hom n).comp ((SquareComm.inv e e' h).comp
    ((SquareComm.rightUnitor_inv n₂).comp (h'.whiskerLeft n₂)))

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A)))

section Squares

variable (G : LinearModuleEnd k A) (c : C) (m : M)

/-- The first end of the squares of an endofunctor with the half-braiding at the actions. -/
abbrev restSource : G.1.obj (X.obj.1.obj (A.actObj c m)) ⟶ X.obj.1.obj (A.actObj c (G.1.obj m)) :=
  X.obj.1.χApp G (A.actObj c m) ≫ X.obj.1.map (backApp G c m)

/-- The second end of these squares. -/
abbrev restTarget : G.1.obj (A.actObj c (X.obj.1.obj m)) ⟶ A.actObj c (X.obj.1.obj (G.1.obj m)) :=
  backApp G c (X.obj.1.obj m) ≫ (A.actBy c).map (X.obj.1.χApp G m)

/-- The exchange with the actions is the half-braiding, compatibly with the endofunctors. -/
theorem legsComm_backCross : LegsComm (B := M) (x := restSource X G c m) (x' := restTarget X G c m)
    (actionSquare (passMap (restHalfBraided X) ((comm k A).obj c)).hom G m)
    (actionSquare (X.braiding.app ((comm k A).obj c)).hom G m)
    (G.1.map₂ (backCross X c m).hom) (backCross X c (G.1.obj m)).hom := by
  have h := core_turnSplit_legs (Q := M) (exchangeSplit ((comm k A).obj c).1 (restObj X) G m)
    (exchangeSplit ((comm k A).obj c).1 G (restObj X) m) (backCross X c (G.1.obj m))
    (G.1.map₂Iso (backCross X c m)) (actionSquare (X.braiding.app ((comm k A).obj c)).hom G m)
  have e := (actionSquare_passMap (restHalfBraided X) ((comm k A).obj c) G m).trans
    (congrArg (fun q ↦ invertSquare (E := M) (Bicategory.conjSquare q
        (exchangeSplit ((comm k A).obj c).1 G (restObj X) m)
        (exchangeSplit ((comm k A).obj c).1 (restObj X) G m)))
      (exchangeSquare_restPass X G c m))
  exact (congrArg (fun q ↦ LegsComm (B := M) (x := restSource X G c m) (x' := restTarget X G c m)
    q _ _ _) e).mpr h

/-- The identity, beside the action of an object, has the squares of an identity. -/
theorem legsComm_restBack_right :
    LegsComm (B := M) (x := restSource X G c m) (x' := restSource X G c m)
      (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom (restBack X)
        (𝟙 ((comm k A).obj c))).hom G m)
      (whiskerRightIso (G.1.mapId _) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm)
      (G.1.map₂ (readRight k (evalModule k A) (restBack X) ((comm k A).obj c) m).hom)
      (readRight k (evalModule k A) (restBack X) ((comm k A).obj c) (G.1.obj m)).hom := by
  have h₁ := actionSquare_tensorRight (restBack X) ((comm k A).obj c) G m
  have h₂ := (isModuleModification_iff _).1 (preWhiskerIdIso ((comm k A).obj c).1 X.obj.1).hom.2 G m
  rw [actionSquare_pre, actionSquare_id (((comm k A).obj c).1.comp X.obj.1)] at h₂
  exact (LegsComm.comp (B := M) (x := restSource X G c m) (x' := restSource X G c m) h₁ h₂).of_eq
    ((congrArg (_ ≫ ·) (G.1.map₂_id _)).trans (Category.comp_id _)) (Category.comp_id _)

/-- The identity, below the action of an object, has the squares of an identity. -/
theorem legsComm_restBack_left :
    LegsComm (B := M) (x := restTarget X G c m) (x' := restTarget X G c m)
      (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 ((comm k A).obj c))
        (restBack X)).hom G m)
      (whiskerRightIso (G.1.mapId _) _ ≪≫ λ_ _ ≪≫ (ρ_ _).symm)
      (G.1.map₂ (readLeft k (evalModule k A) ((comm k A).obj c) (restBack X) m ≪≫
        (A.actBy c).mapId _).hom)
      (readLeft k (evalModule k A) ((comm k A).obj c) (restBack X) (G.1.obj m) ≪≫
        (A.actBy c).mapId _).hom := by
  have h₁ := actionSquare_tensorLeft ((comm k A).obj c) (restBack X) G m
  have h₂ := (isModuleModification_iff _).1
    (postWhiskerIdIso X.obj.1 ((comm k A).obj c).1).hom.2 G m
  rw [actionSquare_post, actionSquare_id (X.obj.1.comp ((comm k A).obj c).1)] at h₂
  exact (LegsComm.comp (B := M) (x := restTarget X G c m) (x' := restTarget X G c m) h₁ h₂).of_eq
    (G.1.map₂_comp _ _).symm rfl

/-- The square of the half-braiding after the identity. -/
theorem legsComm_restBack_before :
    LegsComm (B := M) (x := restSource X G c m) (x' := restTarget X G c m)
      (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom (restBack X)
        (𝟙 ((comm k A).obj c)) ≫ X.braiding.app ((comm k A).obj c)).hom G m)
      (actionSquare (X.braiding.app ((comm k A).obj c)).hom G m)
      (G.1.map₂ ((readRight k (evalModule k A) (restBack X) ((comm k A).obj c) m).hom ▷
        crossApp X c m ≫ (λ_ _).hom))
      ((readRight k (evalModule k A) (restBack X) ((comm k A).obj c) (G.1.obj m)).hom ▷
        crossApp X c (G.1.obj m) ≫ (λ_ _).hom) :=
  core_legsUnitBefore (D := M) (Q := M) (x := restSource X G c m) (z := restTarget X G c m)
    G.1.toPseudofunctor (actionSquare_comp ((OppEnd.monoidal k (evalModule k A)).tensorHom
      (restBack X) (𝟙 ((comm k A).obj c))).hom (X.braiding.app ((comm k A).obj c)).hom G m)
    (legsComm_restBack_right X G c m)

/-- The square of the passing before the identity. -/
theorem legsComm_restBack_after :
    LegsComm (B := M) (x := restSource X G c m) (x' := restTarget X G c m)
      (actionSquare (passMap (restHalfBraided X) ((comm k A).obj c) ≫ (OppEnd.monoidal k
        (evalModule k A)).tensorHom (𝟙 ((comm k A).obj c)) (restBack X)).hom G m)
      (actionSquare (passMap (restHalfBraided X) ((comm k A).obj c)).hom G m)
      (G.1.map₂ (backApp (restObj X) c m ◁
        (readLeft k (evalModule k A) ((comm k A).obj c) (restBack X) m ≪≫ (A.actBy c).mapId _).hom ≫
          (ρ_ _).hom))
      (backApp (restObj X) c (G.1.obj m) ◁
        (readLeft k (evalModule k A) ((comm k A).obj c) (restBack X) (G.1.obj m) ≪≫
          (A.actBy c).mapId _).hom ≫ (ρ_ _).hom) :=
  core_legsUnitAfter (D := M) (Q := M) (x := restSource X G c m) (z := restTarget X G c m)
    G.1.toPseudofunctor (actionSquare_comp (passMap (restHalfBraided X) ((comm k A).obj c)).hom
      ((OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 ((comm k A).obj c))
        (restBack X)).hom G m)
    (legsComm_restBack_left X G c m)

/-- The component of the cell at an object of the module. -/
def restBackApp :
    ((OppEnd.monoidal k (evalModule k A)).tensorHom (restBack X) (𝟙 ((comm k A).obj c)) ≫
        X.braiding.app ((comm k A).obj c)).hom.trans.app m ≅
      ((sharpBraiding (restHalfBraided X)).app ((comm k A).obj c) ≫
        (OppEnd.monoidal k (evalModule k A)).tensorHom (𝟙 ((comm k A).obj c))
          (restBack X)).hom.trans.app m :=
  whiskerRightIso (readRight k (evalModule k A) (restBack X) ((comm k A).obj c) m) _ ≪≫
    λ_ _ ≪≫ (backCross X c m).symm ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ (readLeft k (evalModule k A) ((comm k A).obj c) (restBack X) m ≪≫
      (A.actBy c).mapId _).symm

/-- The components of the cell as composites with identities. -/
theorem core_restBackApp_hom :
    ((readRight k (evalModule k A) (restBack X) ((comm k A).obj c) m).hom ▷
        crossApp X c m ≫ (λ_ _).hom) ≫ (backCross X c m).inv ≫
      (whiskerLeftIso (backApp (restObj X) c m)
        (readLeft k (evalModule k A) ((comm k A).obj c) (restBack X) m ≪≫ (A.actBy c).mapId _) ≪≫
          ρ_ _).inv = (restBackApp X c m).hom :=
  core_unitCell (Q := M) (readRight k (evalModule k A) (restBack X) ((comm k A).obj c) m)
    (backCross X c m)
    (readLeft k (evalModule k A) ((comm k A).obj c) (restBack X) m ≪≫ (A.actBy c).mapId _)

/-- The components commute with the squares of the endofunctors. -/
theorem legsComm_restBackApp :
    LegsComm (B := M) (x := restSource X G c m) (x' := restTarget X G c m)
      (actionSquare ((OppEnd.monoidal k (evalModule k A)).tensorHom (restBack X)
        (𝟙 ((comm k A).obj c)) ≫ X.braiding.app ((comm k A).obj c)).hom G m)
      (actionSquare (passMap (restHalfBraided X) ((comm k A).obj c) ≫ (OppEnd.monoidal k
        (evalModule k A)).tensorHom (𝟙 ((comm k A).obj c)) (restBack X)).hom G m)
      (G.1.map₂ (restBackApp X c m).hom) (restBackApp X c (G.1.obj m)).hom :=
  ((legsComm_restBack_before X G c m).comp
    ((LegsComm.inv (G.1.map₂Iso (backCross X c m)) (backCross X c (G.1.obj m))
      (legsComm_backCross X G c m)).comp
      (LegsComm.inv (G.1.map₂Iso (whiskerLeftIso (backApp (restObj X) c m)
        (readLeft k (evalModule k A) ((comm k A).obj c) (restBack X) m ≪≫ (A.actBy c).mapId _) ≪≫
          ρ_ _)) (whiskerLeftIso (backApp (restObj X) c (G.1.obj m))
        (readLeft k (evalModule k A) ((comm k A).obj c) (restBack X) (G.1.obj m) ≪≫
          (A.actBy c).mapId _) ≪≫ ρ_ _) (legsComm_restBack_after X G c m)))).of_eq
    (core_mapThree (D := M) (Q := M) G.1.toPseudofunctor (core_restBackApp_hom X c m))
    (core_restBackApp_hom X c (G.1.obj m))

end Squares

/-- The components are natural in the object of the module. -/
theorem squareComm_restBackApp (c : C) {m m' : M} (x : m ⟶ m') :
    SquareComm (C := M)
      (((OppEnd.monoidal k (evalModule k A)).tensorHom (restBack X) (𝟙 ((comm k A).obj c)) ≫
        X.braiding.app ((comm k A).obj c)).hom.trans.naturality x)
      ((passMap (restHalfBraided X) ((comm k A).obj c) ≫ (OppEnd.monoidal k
        (evalModule k A)).tensorHom (𝟙 ((comm k A).obj c)) (restBack X)).hom.trans.naturality x)
      (restBackApp X c m).hom (restBackApp X c m').hom := by
  let N := exchangeNat ((comm k A).obj c).1 (restObj X) x
  have h₁ := squareComm_readRight k (evalModule k A) (restBack X) ((comm k A).obj c) x
  have h₂ := (squareComm_readLeft k (evalModule k A) ((comm k A).obj c) (restBack X) x).comp
    (SquareComm.mapId_hom (A.actBy c) (X.obj.1.map x))
  have h := (SquareComm.whiskerRight (C := M) h₁ (crossObject X c x)).comp
    ((SquareComm.leftUnitor_hom (crossObject X c x)).comp
      ((SquareComm.inv _ _ (backCross_object X c x)).comp ((SquareComm.rightUnitor_inv N).comp
        ((SquareComm.inv (readLeft k (evalModule k A) ((comm k A).obj c) (restBack X) m ≪≫
            (A.actBy c).mapId _) (readLeft k (evalModule k A) ((comm k A).obj c) (restBack X) m' ≪≫
            (A.actBy c).mapId _) h₂).whiskerLeft N))))
  exact (congrArg₂ (fun p q ↦ SquareComm (C := M) p q _ _)
    (naturality_comp_eq_pasteNat _ (X.braiding.app ((comm k A).obj c)).hom.trans x)
    (naturality_comp_eq_pasteNat (passMap (restHalfBraided X) ((comm k A).obj c)).hom.trans
      _ x)).mpr h

/-- **The cell of the identity at the action of an object.** -/
def restBackCell (c : C) : CellAt (S := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator)
    (sharpBraiding (restHalfBraided X)).app X.braiding.app (restBack X) ((comm k A).obj c) :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m ↦ restBackApp X c m)
      fun x ↦ squareComm_restBackApp X c x)
    ((isModuleModification_iff _).2 fun G m ↦ legsComm_restBackApp X G c m))

/-- The square of the cell at an object. -/
theorem squareAt_restBackCell (c : C) (m : M) :
    squareAt k (evalModule k A) (restBackCell X c) m =
      λ_ _ ≪≫ (backCross X c m).symm ≪≫ (ρ_ _).symm ≪≫
        whiskerLeftIso _ ((A.actBy c).mapId _).symm :=
  core_readUnitCell (Q := M) _ _ _ _

/-- **The cells are natural in the acting object.** -/
theorem restBackCell_natural {c c' : C} (f : c ⟶ c') :
    CellsCommute (sharpBraiding (restHalfBraided X)).squares X.braiding.squares
      ((comm k A).map f) (restBackCell X c) (restBackCell X c') := by
  refine (cellsCommute_iff k (evalModule k A) _ _ ((comm k A).map f) _ _).2 fun m ↦ ?_
  rw [natSquare_sharpBraiding, squareAt_restBackCell, squareAt_restBackCell]
  exact core_squareUnits (Q := M) (backCross_action X f m)
    ((actTrans A f).naturality_id (X.obj.1.obj m))

end FurtherProofs.EmergentFermions

end
