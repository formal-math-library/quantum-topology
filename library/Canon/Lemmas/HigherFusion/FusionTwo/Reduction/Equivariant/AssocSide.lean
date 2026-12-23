/-
The sides of the cubes between the two iterated actions.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ActionHom

/-!
# Acting with a tensor product and acting twice

The associativity of the action carries lifts along `c ⊗ d ▷ -` to pairs of lifts along `d ▷ -`
and `c ▷ -`: the cells of a module 2-functor close cubes with the sides built from them.

* `HigherFusion.Reduction.assocSide`, `HigherFusion.Reduction.assocLeg`: the sides.
* `HigherFusion.Reduction.assocLeg_cube`, `HigherFusion.Reduction.assoc_cube_liftMap`: the cubes.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

/-- A square with both legs moved along isomorphisms. -/
theorem legsComm_conj {B : Type u} [Bicategory.{w, v} B] {a a' b b' : B} {x : a ⟶ b}
    {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} (s : u ≅ u₂) (n : u₂ ≫ x' ≅ x ≫ v₂)
    (t : v ≅ v₂) :
    LegsComm (whiskerRightIso s x' ≪≫ n ≪≫ whiskerLeftIso x t.symm) n s.hom t.hom := by
  simp [LegsComm]

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M} {c d : C}

/-- The associativity over a square of acting twice, next to the image of a lift. -/
def assocSide {X Y P Q : M} {x : X ⟶ Y} {x' : P ⟶ Q} {u : (actLeft A d).obj X ⟶ P}
    {v : (actLeft A d).obj Y ⟶ Q} (n : u ≫ x' ≅ (actLeft A d).map x ≫ v) :
    (A.assocApp c d X ≫ (actLeft A c).map u) ≫ (actLeft A c).map x' ≅
      (actLeft A (MC.tensorObj c d)).map x ≫ (A.assocApp c d Y ≫ (actLeft A c).map v) :=
  sqVPaste (A.assocIdNat c d x).symm ((actLeft A c).mapSquare n)

/-- The squares of the associativity at identities, merged, along composites. -/
theorem assocIdNat_symm_mapComp {X Y Z : M} (x : X ⟶ Y) (y : Y ⟶ Z) :
    SquareComm (pasteNat (A.assocIdNat c d x).symm (A.assocIdNat c d y).symm)
      (A.assocIdNat c d (x ≫ y)).symm ((actLeft A (MC.tensorObj c d)).mapComp x y).inv
      (A.mergeRight₂ c d x y).hom := by
  rw [actLeft_mapComp_inv, ← sqVPaste_symm]
  exact SquareComm.of_legsComm (n := sqVPaste (A.assocIdNat c d x) (A.assocIdNat c d y))
    (A.assocIdNat_comp c d x y)

/-- The sides along composites. -/
theorem assocSide_mapComp {X Y Z P Q R : M} {x : X ⟶ Y} {y : Y ⟶ Z} {x' : P ⟶ Q} {y' : Q ⟶ R}
    {u : (actLeft A d).obj X ⟶ P} {v : (actLeft A d).obj Y ⟶ Q} {t : (actLeft A d).obj Z ⟶ R}
    (n : u ≫ x' ≅ (actLeft A d).map x ≫ v) (m : v ≫ y' ≅ (actLeft A d).map y ≫ t) :
    SquareComm (pasteNat (assocSide (c := c) n) (assocSide m))
      (assocSide (liftPaste (actLeft A d) n m))
      ((actLeft A (MC.tensorObj c d)).mapComp x y).inv ((actLeft A c).mapComp x' y').inv := by
  have e₁ : (A.mergeRight₂ c d x y).hom =
      ((actLeft A c).mapComp ((actLeft A d).map x) ((actLeft A d).map y)).inv ≫
        (actLeft A c).map₂ ((actLeft A d).mapComp x y).inv := by
    rw [actLeft_mapComp_inv, actLeft_mapComp_inv]
    rfl
  have hm := (SquareComm.inv ((actLeft A c).mapComp _ _) ((actLeft A c).mapComp x' y')
    (SquareComm.mapComp_hom (actLeft A c) n m)).comp
    (SquareComm.map (actLeft A c) (pasteNat_liftPaste (actLeft A d) n m))
  rw [(actLeft A c).map₂_id, Category.comp_id, ← e₁] at hm
  have h := (assocIdNat_symm_mapComp x y).sqVPaste hm
  unfold assocSide
  erw [pasteNat_sqVPaste]
  exact h

variable (F : ModuleTwoFunctor A A)

/-- The cell of associativity of a module 2-functor, as a lift. -/
def omegaLeg (X : M) :
    (A.assocApp c d (F.obj X) ≫ (actLeft A c).map (F.χApp d X)) ≫ F.χApp c (A.actObj d X) ≅
      F.χApp (MC.tensorObj c d) X ≫ F.map (A.assocApp c d X) :=
  α_ _ _ _ ≪≫ (F.ω c d X).symm

/-- The side over a 1-morphism out of a singly acted object. -/
def assocLeg {X P : M} (u : (actLeft A d).obj X ⟶ P) :
    (A.assocApp c d (F.obj X) ≫ (actLeft A c).map (F.χApp d X ≫ F.map u)) ≫ F.χApp c P ≅
      F.χApp (MC.tensorObj c d) X ≫ F.map (A.assocApp c d X ≫ (actLeft A c).map u) :=
  whiskerRightIso (whiskerLeftIso (A.assocApp c d (F.obj X))
      ((actLeft A c).mapComp (F.χApp d X) (F.map u)) ≪≫ (α_ _ _ _).symm) (F.χApp c P) ≪≫
    sqVPaste (omegaLeg F X) (F.χNat (𝟙 c) u) ≪≫
    whiskerLeftIso (F.χApp (MC.tensorObj c d) X)
      (F.toPseudofunctor.mapComp (A.assocApp c d X) ((actLeft A c).map u)).symm

/-- The cells of associativity are natural along a 1-morphism. -/
theorem omegaLeg_cube {X Y : M} (x : X ⟶ Y) :
    SquareComm (pasteNat (omegaLeg F X) (F.toPseudofunctor.mapSquare (A.assocIdNat c d x).symm))
      (pasteNat (assocSide (c := c) ((chiLeft d F).naturality x).symm) (omegaLeg F Y))
      ((chiLeft (MC.tensorObj c d) F).naturality x).symm.hom
      ((chiLeft c F).naturality ((actLeft A d).map x)).symm.hom := by
  let Q := MC.tensorObj c d
  let η : (MC.tensorHom (𝟙 c) (𝟙 d) ×ₘ x : (Q, X) ⟶ (Q, Y)) ⟶ (𝟙 Q ×ₘ x) :=
    (MC.tensorIdIso c d).hom ×ₘ 𝟙 x
  let s := A.actHomIso (MC.tensorIdIso c d).symm (Iso.refl (F.map x))
  let t := A.actHomIso (MC.tensorIdIso c d).symm (Iso.refl x)
  have hχ : LegsComm (F.χNat (𝟙 Q) x) (F.χNat (MC.tensorHom (𝟙 c) (𝟙 d)) x) s.hom
      (F.map₂ t.hom) := by
    have h := F.χ.naturality_naturality
      (f := (𝟙 Q ×ₘ x : (Q, X) ⟶ (Q, Y))) (g := MC.tensorHom (𝟙 c) (𝟙 d) ×ₘ x)
      ((MC.tensorIdIso c d).inv ×ₘ 𝟙 x)
    change A.act.map₂ (f := 𝟙 Q ×ₘ F.map x) (g := MC.tensorHom (𝟙 c) (𝟙 d) ×ₘ F.map x)
      ((MC.tensorIdIso c d).inv ×ₘ F.map₂ (𝟙 x)) ▷ _ ≫ _ = _ at h
    rw [F.map₂_id] at h
    exact h
  have hA : ∀ {X Y : M} (y : X ⟶ Y), LegsComm (A.assocIdNat c d y)
      (A.assocNat (𝟙 c) (𝟙 d) y) (A.actHomIso (MC.tensorIdIso c d).symm (Iso.refl y)).hom (𝟙 _) :=
    fun y => LegsComm.trans_left _ _
  have h₁ : LegsComm (pasteNat (F.χNat (𝟙 Q) x) (F.toPseudofunctor.mapSquare (A.assocIdNat c d x)))
      (pasteNat (F.χNat (MC.tensorHom (𝟙 c) (𝟙 d)) x)
        (F.toPseudofunctor.mapSquare (A.assocNat (𝟙 c) (𝟙 d) x))) s.hom (𝟙 _) :=
    sqPaste2_legs hχ (by
      have h := F.toPseudofunctor.mapSquare_legsComm (hA x)
      rw [F.map₂_id] at h
      exact h)
  have h₂ : LegsComm
      (pasteNat (A.assocIdNat c d (F.map x))
        (pasteNat (A.actNat (idNat (𝟙 c)) (F.χNat (𝟙 d) x))
          (F.χNat (𝟙 c) (A.actHom (𝟙 d) x))))
      (pasteNat (A.assocNat (𝟙 c) (𝟙 d) (F.map x))
        (pasteNat (A.actNat (idNat (𝟙 c)) (F.χNat (𝟙 d) x))
          (F.χNat (𝟙 c) (A.actHom (𝟙 d) x)))) s.hom (𝟙 _) :=
    sqPaste2_legs (hA (F.map x)) (sqPaste2_legs (LegsComm.refl _) (LegsComm.refl _))
  have h : SquareComm _ _ (F.ω c d X ≪≫ (α_ _ _ _).symm).hom (F.ω c d Y ≪≫ (α_ _ _ _).symm).hom :=
    (SquareComm.of_split_legs (r := 𝟙 _) (Category.comp_id _) h₁ h₂
      (F.ω_naturality (𝟙 c) (𝟙 d) x)).comp (SquareComm.associator_inv _ _ _)
  have hT := SquareComm.transpose _ _ _ _ _ _ h
  have hU := SquareComm.inv
    (F.χNat (𝟙 Q) x) (F.χNat (𝟙 c) (A.actHom (𝟙 d) x))
    (SquareComm.transpose _ _ (F.χNat (𝟙 Q) x).symm _ (pasteNat _ _).symm
      (F.toPseudofunctor.mapSquare (A.assocIdNat c d x)).symm hT)
  have e₁ : pasteNat (A.assocIdNat c d (F.map x)).symm.symm
        (A.actNat (idNat (𝟙 c)) (F.χNat (𝟙 d) x)).symm.symm =
      (assocSide (c := c) ((chiLeft d F).naturality x).symm).symm := by
    refine Eq.trans ?_ (sqVPaste_symm (A.assocIdNat c d (F.map x)).symm
      ((actLeft A c).mapSquare ((chiLeft d F).naturality x).symm)).symm
    refine congrArg (pasteNat _) (Iso.ext ?_)
    refine Eq.trans ?_ (congrArg Iso.inv
      (Pseudofunctor.mapSquare_symm (actLeft A c) ((chiLeft d F).naturality x))).symm
    exact (actLeft_actNat A c _).symm
  rw [Pseudofunctor.mapSquare_symm]
  exact (congrArg (fun n => SquareComm _ (pasteNat n.symm _) _ _) e₁).mp hU

/-- The sides over 1-morphisms close a cube along a lift. -/
theorem assocLeg_cube {X Y P Q : M} {x : X ⟶ Y} {x' : P ⟶ Q} {u : (actLeft A d).obj X ⟶ P}
    {v : (actLeft A d).obj Y ⟶ Q} (n : u ≫ x' ≅ (actLeft A d).map x ≫ v) :
    SquareComm (pasteNat (assocLeg (c := c) F u) (F.toPseudofunctor.mapSquare (assocSide n)))
      (pasteNat (assocSide (liftMap (actLeft A d) (chiLeft d F) n)) (assocLeg F v))
      ((chiLeft (MC.tensorObj c d) F).naturality x).symm.hom
      ((chiLeft c F).naturality x').symm.hom := by
  have h₂ := SquareComm.inv _ _ ((chiLeft c F).naturality_squareComm n)
  rw [Pseudofunctor.mapSquare_comp, Pseudofunctor.mapSquare_comp] at h₂
  have h := (omegaLeg_cube (c := c) F x).sqVPaste h₂
  erw [← pasteNat_sqVPaste, ← pasteNat_sqVPaste] at h
  have hleg : ∀ {X P : M} (u : (actLeft A d).obj X ⟶ P),
      LegsComm (assocLeg (c := c) F u) (sqVPaste (omegaLeg F X) (F.χNat (𝟙 c) u))
        (whiskerLeftIso (A.assocApp c d (F.obj X))
          ((actLeft A c).mapComp (F.χApp d X) (F.map u)) ≪≫ (α_ _ _ _).symm).hom
        (F.toPseudofunctor.mapComp (A.assocApp c d X) ((actLeft A c).map u)).hom := by
    intro X P u
    exact legsComm_conj _ _ _
  have hF := LegsComm.inv (F.toPseudofunctor.mapComp _ _).symm (F.toPseudofunctor.mapComp _ _).symm
    (F.toPseudofunctor.mapSquare_sqVPaste (A.assocIdNat c d x).symm ((actLeft A c).mapSquare n))
  have hL := LegsComm.inv ((actLeft A c).mapComp _ _).symm ((actLeft A c).mapComp _ _).symm
    ((actLeft A c).mapSquare_sqVPaste ((chiLeft d F).naturality x).symm
      (F.toPseudofunctor.mapSquare n))
  have hS := (LegsComm.sqVPaste_left (A.assocIdNat c d (F.map x)).symm hL).comp
    (sqVPaste_assoc_legs _ _ _)
  exact SquareComm.of_split_legs (r := (F.toPseudofunctor.mapComp _ _).inv) (Iso.hom_inv_id _)
    (sqPaste2_legs (hleg u) hF) (sqPaste2_legs hS (hleg v)) h

/-- The image of a cube over the two iterated actions. -/
theorem assoc_cube_liftMap {X Y P Q P' Q' : M} {x : X ⟶ Y} {xd : P ⟶ Q}
    {ud : (actLeft A d).obj X ⟶ P} {vd : (actLeft A d).obj Y ⟶ Q}
    {nd : ud ≫ xd ≅ (actLeft A d).map x ≫ vd} {P'' Q'' : M} {u' : (actLeft A c).obj P ⟶ P''}
    {v' : (actLeft A c).obj Q ⟶ Q''} {x'' : P'' ⟶ Q''}
    {uQ : (actLeft A (MC.tensorObj c d)).obj X ⟶ P'}
    {vQ : (actLeft A (MC.tensorObj c d)).obj Y ⟶ Q'} {xQ : P' ⟶ Q'}
    {n : uQ ≫ xQ ≅ (actLeft A (MC.tensorObj c d)).map x ≫ vQ}
    {n' : u' ≫ x'' ≅ (actLeft A c).map xd ≫ v'} {ip : P' ⟶ P''} {iq : Q' ⟶ Q''}
    {su : (A.assocApp c d X ≫ (actLeft A c).map ud) ≫ u' ≅ uQ ≫ ip}
    {sv : (A.assocApp c d Y ≫ (actLeft A c).map vd) ≫ v' ≅ vQ ≫ iq}
    {sx : ip ≫ x'' ≅ xQ ≫ iq}
    (h : SquareComm (pasteNat su sx) (pasteNat (assocSide nd) sv) n.hom n'.hom) :
    SquareComm
      (pasteNat (pasteNat (assocLeg F ud) (F.toPseudofunctor.mapSquare su))
        (F.toPseudofunctor.mapSquare sx))
      (pasteNat (assocSide (liftMap (actLeft A d) (chiLeft d F) nd))
        (pasteNat (assocLeg F vd) (F.toPseudofunctor.mapSquare sv)))
      (liftMap (actLeft A (MC.tensorObj c d)) (chiLeft (MC.tensorObj c d) F) n).hom
      (liftMap (actLeft A c) (chiLeft c F) n').hom :=
  SquareComm.stack (assocLeg_cube F nd) (mapSquare_cube F.toPseudofunctor h)

end HigherFusion.Reduction
