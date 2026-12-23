/-
Passing the endofunctors is natural.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.BiadjointDual
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeLaws
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.RestSquare

/-!
# The restored half-braiding is natural

Let `X` be a half-braided object among the endofunctors over the endofunctors of a module
2-category. Its exchange with an endofunctor `G` commutes with the action, so that the endofunctor
restored from `X` passes `G`. Passing is natural in `G`.

* `FurtherProofs.EmergentFermions.restPass`: passing an endofunctor.
* `FurtherProofs.EmergentFermions.overCell_restSquare`: the half-braiding with the actions
  commutes with the exchange of 1-morphisms.
* `FurtherProofs.EmergentFermions.restNat`: passing is natural.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory (pasteNat)
open CategoryTheory.Pseudofunctor (OverCell)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {E : Type u₁} [Bicategory.{w₁, v₁} E] {F : D ⥤ᵖ E}

/-- The inverse squares of a natural square lie over the squares in which it is natural. -/
theorem core_overInvert {z z₁ y y₁ x x₁ v₀ v₁ : E} {W W₁ V V₁ : D} {l : z ⟶ x} {r : x ⟶ v₀}
    {p : v₀ ⟶ F.obj V} {v : z ⟶ y} {l' : y ⟶ F.obj W} {r' : W ⟶ V} {l₁ : z₁ ⟶ x₁} {r₁ : x₁ ⟶ v₁}
    {p₁ : v₁ ⟶ F.obj V₁} {w₁ : z₁ ⟶ y₁} {l₁' : y₁ ⟶ F.obj W₁} {r₁' : W₁ ⟶ V₁}
    {B : v ≫ l' ≫ F.map r' ≅ (l ≫ r) ≫ p} {B' : w₁ ≫ l₁' ≫ F.map r₁' ≅ (l₁ ≫ r₁) ≫ p₁}
    {t₀ : z ⟶ z₁} {t₁ : y ⟶ y₁} {t₂ : W ⟶ W₁} {s : V ⟶ V₁} {u₂ : x ⟶ x₁} {u₃ : v₀ ⟶ v₁}
    {ν : v ≫ t₁ ≅ t₀ ≫ w₁} {S : t₁ ≫ l₁' ≅ l' ≫ F.map t₂} {σ : t₂ ≫ r₁' ≅ r' ≫ s}
    {τ : t₀ ≫ l₁ ≅ l ≫ u₂} {μ : u₂ ≫ r₁ ≅ r ≫ u₃} {κ : u₃ ≫ p₁ ≅ p ≫ F.map s}
    {P : t₀ ≫ l₁ ≫ r₁ ≅ (l ≫ r) ≫ u₃} {Q : t₁ ≫ l₁' ≫ F.map r₁' ≅ (l' ≫ F.map r') ≫ F.map s}
    (hP : P = pasteNat τ μ) (hQ : Q = pasteNat S (F.mapSquare σ))
    (h : SquareComm (pasteNat ν B') (pasteNat B κ.symm) P.hom Q.hom) :
    F.OverCell (F.compOver (pasteNat ν.symm S) (invertSquare B'))
      (F.compOver (invertSquare B) (pasteNat μ κ)) τ.hom σ.hom := by
  subst hP hQ
  rw [core_overSquare_iff]
  exact ((SquareComm.associator_hom _ _ _).comp (SquareComm.inv B.symm B'.symm
    (SquareComm.transpose ν B' B κ.symm _ _ h))).comp (SquareComm.associator_hom _ _ _)

/-- An inverted square with its ends replaced. -/
theorem core_readsReplaced {z w a b : E} {X Y : D} {l : z ⟶ a} {r : a ⟶ F.obj X} {v : z ⟶ w}
    {l' : w ⟶ b} {r' : b ⟶ F.obj Y} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y} {p : X ⟶ Y}
    (S : l ≫ r ≫ F.map p ≅ (v ≫ l') ≫ r') (L : e ≅ l ≫ r) (R : e' ≅ l' ≫ r') :
    ReadsOver F (whiskerLeftIso v R ≪≫ (α_ _ _ _).symm ≪≫ S.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso L.symm _) (Iso.refl _) (Iso.refl _) L R (invertSquare S) := by
  simpa only [invertSquare, Iso.trans_assoc] using readsOver_of_overCell (F := F) L R
    (eu := Iso.refl _) (ep := Iso.refl _) (OverCell.refl (F := F) (invertSquare S))

/-- A square with outer legs read along isomorphisms. -/
theorem core_readEnds {a b c d : E} {f f₀ : a ⟶ b} {p : b ⟶ c} {q : a ⟶ d} {g g₀ : d ⟶ c}
    (r : f ≅ f₀) (l : g ≅ g₀) (S : f₀ ≫ p ≅ q ≫ g₀) :
    Reads (whiskerRightIso r p ≪≫ S ≪≫ whiskerLeftIso q l.symm).hom
      (readComp (r ≪≫ Iso.refl _) (Iso.refl _)) (readComp (Iso.refl _) (l ≪≫ Iso.refl _))
      S.hom := by
  simp [Reads, readComp]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A))) {G G' : LinearModuleEnd k A}

/-- The endofunctor passes the endofunctors. -/
def restPass (G : LinearModuleEnd k A) :
    (LinearModuleEnd.monoidal k A).tensorObj (restObj X) G ⟶
      (LinearModuleEnd.monoidal k A).tensorObj G (restObj X) :=
  (commutesWithAction_exchange X G).hom

/-- Passing is an equivalence. -/
theorem isEquivalence_restPass (G : LinearModuleEnd k A) :
    Bicategory.IsEquivalence (restPass X G) :=
  LinearModuleEnd.isEquivalence_of_app (restPass X G) fun m => X.obj.1.isEquivalence_χApp G m

/-- The square of the exchange with the action of an object reads as the half-braiding. -/
theorem readsOver_restSquare (G : LinearModuleEnd k A) (c : C) (m : M) :
    ReadsOver (A.actBy c) (restSquare X G c m) (Iso.refl _) (Iso.refl _)
      (exchangeSplit ((comm k A).obj c).1 G (restObj X) m ≪≫
        whiskerRightIso (G.1.map₂Iso (backCross X c m)) _)
      (exchangeSplit ((comm k A).obj c).1 (restObj X) G m ≪≫
        whiskerLeftIso _ (backCross X c (G.1.obj m)))
      (invertSquare (actionSquare (X.braiding.app ((comm k A).obj c)).hom G m)) :=
  core_readsReplaced (D := M) (E := M) (F := A.actBy c) _ _ _

/-- The half-braiding with the action of an object commutes with the exchange of 1-morphisms. -/
theorem overCell_restSquare (θ : G ⟶ G') (c : C) (m : M) :
    OverCell (F := A.actBy c)
      (Pseudofunctor.compOver (F := A.actBy c)
        (exchangeAt ((comm k A).obj c).1 θ (crossApp X c m))
        (invertSquare (actionSquare (X.braiding.app ((comm k A).obj c)).hom G' m)))
      (Pseudofunctor.compOver (F := A.actBy c)
        (invertSquare (actionSquare (X.braiding.app ((comm k A).obj c)).hom G m))
        (pasteNat (X.obj.1.toPseudofunctor.mapSquare (exchangeSquare ((comm k A).obj c).1 θ m))
          (crossObject X c (θ.hom.trans.app m))))
      (exchangeSquare X.obj.1 θ (A.actObj c m)).hom (exchangeSquare X.obj.1 θ m).hom :=
  core_overInvert (D := M) (E := M) (F := A.actBy c)
    (exchangeSquare_composite ((comm k A).obj c).1 X.obj.1 θ m)
    (exchangeSquare_composite X.obj.1 ((comm k A).obj c).1 θ m)
    (actionSquare_exchangeSquare (X.braiding.app ((comm k A).obj c)).hom θ m)

/-- The action of an object exchanges with passing along the square of the half-braiding. -/
theorem exchangeSquare_restPass (G : LinearModuleEnd k A) (c : C) (m : M) :
    exchangeSquare ((comm k A).obj c).1 (restPass X G) m = restSquare X G c m :=
  (commutesWithAction_exchange X G).exchangeSquare_hom c m

/-- Passing is natural in the endofunctor, at an object. -/
def restNatApp (θ : G ⟶ G') (m : M) :
    ((LinearModuleEnd.monoidal k A).tensorHom (𝟙 (restObj X)) θ ≫ restPass X G').hom.trans.app m ≅
      (restPass X G ≫
        (LinearModuleEnd.monoidal k A).tensorHom θ (𝟙 (restObj X))).hom.trans.app m :=
  whiskerRightIso (OppEnd.readRight k A θ (restObj X) m) _ ≪≫ exchangeSquare X.obj.1 θ m ≪≫
    whiskerLeftIso _ (OppEnd.readLeft k A (restObj X) θ m).symm

/-- The comparison is natural in the object. -/
theorem restNatApp_naturality (θ : G ⟶ G') {m m' : M} (x : m ⟶ m') :
    SquareComm
      (((LinearModuleEnd.monoidal k A).tensorHom (𝟙 (restObj X)) θ ≫
        restPass X G').hom.trans.naturality x)
      ((restPass X G ≫
        (LinearModuleEnd.monoidal k A).tensorHom θ (𝟙 (restObj X))).hom.trans.naturality x)
      (restNatApp X θ m).hom (restNatApp X θ m').hom :=
  ((squareComm_readRight k A θ (restObj X) x).whiskerRight (exchangeNat X.obj.1 G' x)).comp
    ((exchangeSquare_squareComm X.obj.1 θ x).comp
      (((squareComm_readLeft k A (restObj X) θ x).inv _ _).whiskerLeft (exchangeNat X.obj.1 G x)))

/-- The comparison commutes with the actions of the objects. -/
theorem restNatApp_action (θ : G ⟶ G') (c : C) (m : M) :
    OverCell (F := A.actBy c)
      (exchangeSquare ((comm k A).obj c).1
        ((LinearModuleEnd.monoidal k A).tensorHom (𝟙 (restObj X)) θ ≫ restPass X G') m)
      (exchangeSquare ((comm k A).obj c).1
        (restPass X G ≫ (LinearModuleEnd.monoidal k A).tensorHom θ (𝟙 (restObj X))) m)
      (restNatApp X θ (A.actObj c m)).hom (restNatApp X θ m).hom := by
  have h₁ := (readsOver_exchangeSquare_right ((comm k A).obj c).1 θ (restObj X) m).trans
    (F := A.actBy c) (readsOver_exchangeAt_iso ((comm k A).obj c).1 θ (backCross X c m))
  have h₂ := (readsOver_exchangeSquare_left ((comm k A).obj c).1 (restObj X) θ m).trans
    (F := A.actBy c) ((readsOver_iff_squareComm (F := A.actBy c)
      (L := whiskerLeftIso _ (backCross X c (G.1.obj m)))
      (R := whiskerLeftIso _ (backCross X c (G'.1.obj m)))).2
      ((backCross_object X c (θ.hom.trans.app m)).whiskerLeft
        (X.obj.1.toPseudofunctor.mapSquare (exchangeSquare ((comm k A).obj c).1 θ m))))
  rw [exchangeSquare_comp, exchangeSquare_comp, exchangeSquare_restPass, exchangeSquare_restPass]
  exact overCell_of_readsOver (F := A.actBy c)
    (h₁.compOver (F := A.actBy c) (readsOver_restSquare X G' c m))
    ((readsOver_restSquare X G c m).compOver (F := A.actBy c) h₂)
    (core_readEnds (E := M) _ _ _) (core_readEnds (E := M) _ _ _) (overCell_restSquare X θ c m)

/-- **Passing is natural in the endofunctor.** -/
def restNat (θ : G ⟶ G') :
    (LinearModuleEnd.monoidal k A).tensorHom (𝟙 (restObj X)) θ ≫ restPass X G' ≅
      restPass X G ≫ (LinearModuleEnd.monoidal k A).tensorHom θ (𝟙 (restObj X)) :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m ↦ restNatApp X θ m)
      fun x ↦ restNatApp_naturality X θ x)
    ((isModuleModification_iff_exchangeSquare _).2 fun c m ↦ restNatApp_action X θ c m))

end FurtherProofs.EmergentFermions

end
