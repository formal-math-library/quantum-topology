/-
Squares of equivariant objects with their ends split.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.AssocNaturality
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.UnitHom

/-!
# Squares with split ends

The square of an action on a 1-morphism of pointed objects, when the square of that 1-morphism is
pasted from two, is pasted from the images of these and a square of a module 2-functor.

* `HigherFusion.Reduction.ModuleMerge.splitLeg`: the splitting of an end.
* `HigherFusion.Reduction.ModuleMerge.actSq_of_split`: the pasted square.
* `HigherFusion.Reduction.ModuleMerge.actSq_unitPointed`: the same for the unit.
* `HigherFusion.Reduction.ModuleMerge.actSq_id`: the same for an identity.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A pasted pair of squares whose first is a composite over a changed end. -/
theorem squareComm_split_first {p q r s o p' o' : B} {U : p ⟶ p'} {xu : p' ⟶ q}
    {v : r ⟶ q} {Lx : p ⟶ r} {xw : r ⟶ s} {χ : s ⟶ o} {χ' : q ⟶ o'} {LW : s ⟶ q}
    {LV : p ⟶ s} {X : o ⟶ o'} (N : U ≫ xu ≅ Lx ≫ v) (γ : v ≅ xw ≫ LW) (mc : LV ≅ Lx ≫ xw)
    (n : U ≫ xu ≅ LV ≫ LW) (m : LW ≫ χ' ≅ χ ≫ X)
    (hn : n.hom = N.hom ≫ Lx ◁ γ.hom ≫ (α_ Lx xw LW).inv ≫ mc.inv ▷ LW) :
    SquareComm (pasteNat n m)
      (pasteNat N (whiskerRightIso γ χ' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso xw m ≪≫ (α_ _ _ _).symm))
      (whiskerRightIso mc χ ≪≫ α_ Lx xw χ).hom (𝟙 (xu ≫ χ')) := by
  simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, hn]
  calc
    _ = 𝟙 _ ⊗≫ N.hom ▷ χ' ⊗≫ Lx ◁ γ.hom ▷ χ' ⊗≫ (Lx ≫ xw) ◁ m.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ N.hom ▷ χ' ⊗≫ Lx ◁ γ.hom ▷ χ' ⊗≫ ((Lx ≫ xw) ◁ m.hom ≫ 𝟙 (Lx ≫ xw) ▷ (χ ≫ X)) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ N.hom ▷ χ' ⊗≫ Lx ◁ γ.hom ▷ χ' ⊗≫
          ((Lx ≫ xw) ◁ m.hom ≫ (mc.inv ≫ mc.hom) ▷ (χ ≫ X)) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]
    _ = 𝟙 _ ⊗≫ N.hom ▷ χ' ⊗≫ Lx ◁ γ.hom ▷ χ' ⊗≫
          ((Lx ≫ xw) ◁ m.hom ≫ mc.inv ▷ (χ ≫ X)) ⊗≫ mc.hom ▷ (χ ≫ X) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}

/-- The square of acting on a square is its image. -/
theorem mapSquare_actLeft (c : C) {X Y Z W : M} {a : X ⟶ Y} {b : Y ⟶ W} {a' : X ⟶ Z}
    {b' : Z ⟶ W} (n : a ≫ b ≅ a' ≫ b') :
    (actLeft A c).mapSquare n = A.actNat (idNat (𝟙 c)) n :=
  Iso.ext (actLeft_actNat A c n)

namespace ModuleMerge

variable {K : Type} [Mul K] (W : ModuleMerge A K)

/-- An end split along the action. -/
def splitLeg (c : C) {X Y Z o : M} {x : X ⟶ Z} {y : X ⟶ Y} {z : Y ⟶ Z}
    (χ : (actLeft A c).obj Z ⟶ o) (e : x ≅ y ≫ z) :
    (actLeft A c).map x ≫ χ ≅ (actLeft A c).map y ≫ ((actLeft A c).map z ≫ χ) :=
  whiskerRightIso ((actLeft A c).map₂Iso e ≪≫ (actLeft A c).mapComp y z) χ ≪≫ α_ _ _ _

/-- The square of acting on a 1-morphism with a split square. -/
theorem actSq_of_split {c c' : C} (f : c ⟶ c') {a b : Pointed W.mergeData.T} (φ : a ⟶ b) (i : K)
    {p q : M} {ua : a.obj ⟶ p} {ra : p ⟶ (W.F i).obj a.obj} {ub : b.obj ⟶ q}
    {rb : q ⟶ (W.F i).obj b.obj} {g : p ⟶ q} (ea : a.pt i ≅ ua ≫ ra) (eb : b.pt i ≅ ub ≫ rb)
    {N : φ.hom ≫ ub ≅ ua ≫ g} {R : g ≫ rb ≅ ra ≫ (W.F i).map φ.hom}
    (h : SquareComm (φ.sq i) (pasteNat N R) ea.hom eb.hom) :
    SquareComm (W.actSq f φ i)
      (pasteNat (A.actNat (idNat f) N)
        (pasteNat (A.actNat (idNat f) R) ((W.F i).χNat f φ.hom)))
      (splitLeg c ((W.F i).χApp c a.obj) ea).hom (splitLeg c' ((W.F i).χApp c' b.obj) eb).hom :=
  (((A.actNat_squareComm₂ (idNat f) h).comp
      (SquareComm.inv ((actLeft A c).mapComp _ _).symm ((actLeft A c').mapComp _ _).symm
        (actLeft_mapComp_squareComm f N R))).whiskerRight _).comp
    (SquareComm.associator_hom _ _ _)

/-- The square of the unit of a module 2-functor under the action, with the comparison. -/
def unitStep (c : C) (a : M) (i : K) :
    (actLeft A c).map (A.unitApp ((W.F i).obj a)) ≫ (W.F i).χApp c a ≅
      ((actLeft A c).map ((W.F i).χApp MC.tensorUnit.unit a) ≫
          (W.F i).χApp c (A.actObj MC.tensorUnit.unit a)) ≫
        (W.F i).map (A.actHom (𝟙 c) (A.unitApp a)) :=
  whiskerRightIso ((actLeft A c).map₂Iso ((W.F i).γ a) ≪≫ (actLeft A c).mapComp _ _) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ ((W.F i).χNat (𝟙 c) (A.unitApp a)) ≪≫ (α_ _ _ _).symm

/-- The square of acting on the unit with its end split. -/
theorem actSq_unitPointed (c : C) (a : Pointed W.mergeData.T) (i : K) :
    SquareComm (W.actSq (𝟙 c) (W.unitPointed a) i)
      (pasteNat (A.actNat (idNat (𝟙 c)) (A.unitNat (a.pt i)).symm) (W.unitStep c a.obj i))
      (splitLeg c ((W.F i).χApp c (A.actObj MC.tensorUnit.unit a.obj))
        (Iso.refl (((W.endo MC.tensorUnit.unit).pointedObj a).pt i))).hom
      (𝟙 _) := by
  have h := squareComm_split_first (A.actNat (idNat (𝟙 c)) (A.unitNat (a.pt i)).symm)
    ((actLeft A c).map₂Iso ((W.F i).γ a.obj) ≪≫ (actLeft A c).mapComp _ _)
    ((actLeft A c).mapComp _ _) (A.actNat (idNat (𝟙 c)) (W.unitSq a i))
    ((W.F i).χNat (𝟙 c) (A.unitApp a.obj)) (by
      refine (congrArg Iso.hom (mapSquare_actLeft c (W.unitSq a i))).symm.trans
        ((mapSquare_unitSquare_hom (T := actLeft A c) (A.unitNat (a.pt i))
          ((W.F i).γ a.obj)).trans ?_)
      erw [← mapSquare_actLeft, Pseudofunctor.mapSquare_symm]
      rfl)
  have e : (splitLeg c ((W.F i).χApp c (A.actObj MC.tensorUnit.unit a.obj))
        (Iso.refl (((W.endo MC.tensorUnit.unit).pointedObj a).pt i))).hom =
      (whiskerRightIso ((actLeft A c).mapComp _ _) _ ≪≫ α_ _ _ _).hom := by
    exact congrArg (fun t => t ▷ _ ≫ (α_ _ _ _).hom)
      ((congrArg (· ≫ _) ((actLeft A c).map₂_id _)).trans (Category.id_comp _))
  rw [e]
  exact h

/-- The square of a module 2-functor over a 1-morphism acting on an identity. -/
def idStep {c c' : C} (f : c ⟶ c') (a : M) (i : K) :
    A.actHom f (𝟙 ((W.F i).obj a)) ≫ (W.F i).χApp c' a ≅
      (W.F i).χApp c a ≫ (W.F i).map (A.actHom f (𝟙 a)) :=
  whiskerRightIso (A.actHomIso (Iso.refl f) ((W.F i).mapId a)).symm _ ≪≫
    (W.F i).χNat f (𝟙 a)

/-- The square of `f ▷ 𝟙` with the comparison at an identity moved onto the functor. -/
theorem actSq_id {c c' : C} (f : c ⟶ c') (a : Pointed W.mergeData.T) (i : K) :
    LegsComm (W.actSq f (𝟙 a) i)
      (pasteNat (A.actNat (idNat f) (idNat (a.pt i)).symm) (W.idStep f a.obj i))
      (𝟙 _) (𝟙 _) := by
  have h₁ : LegsComm (Pointed.idSq a i) (idNat (a.pt i)).symm (𝟙 (𝟙 a.obj))
      ((W.F i).mapId a.obj).hom := by
    simp [LegsComm, Pointed.idSq, idNat]
  have h₂ : LegsComm ((W.F i).χNat f (𝟙 a.obj)) (W.idStep f a.obj i)
      (A.actHomIso (Iso.refl f) ((W.F i).mapId a.obj)).hom (𝟙 _) := by
    simp [LegsComm, idStep]
  have h := sqPaste2_legs (actNat_legsComm (𝟙 f) h₁) h₂
  rwa [show A.actHom₂ (𝟙 f) (𝟙 (𝟙 a.obj)) = 𝟙 _ from A.act.map₂_id _] at h

end ModuleMerge

end HigherFusion.Reduction
