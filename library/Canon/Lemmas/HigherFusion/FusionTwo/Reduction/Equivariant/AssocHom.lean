/-
The associativity as a 1-morphism of equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.AssocCube
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.ActionFaces
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares

/-!
# The associativity respects merging

The associativity `(c ⊗ d) ▷ m ⟶ c ▷ (d ▷ m)` has squares built from the cells of the module
2-functors, and these respect the merging cells of equivariant objects.

* `HigherFusion.Reduction.ModuleMerge.assocPointed`: the 1-morphism of pointed objects.
* `HigherFusion.Reduction.ModuleMerge.mem_assocPointed`: it respects the merging cells.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A square after a changed first leg, against itself pasted after an identity square. -/
theorem squareComm_unit_paste {p q s t : B} {a u : p ⟶ q} (e : a ≅ u) {x : p ⟶ s}
    {x' : q ⟶ t} {w : s ⟶ t} (m : u ≫ x' ≅ x ≫ w) :
    SquareComm (pasteNat (ρ_ u ≪≫ e.symm ≪≫ (λ_ a).symm) (whiskerRightIso e x' ≪≫ m)) m
      (λ_ x).hom (λ_ x').hom := by
  simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (e.inv ≫ e.hom) ▷ x' ⊗≫ m.hom ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A cube out of an identity square, read after a changed first leg. -/
theorem squareComm_of_unit_paste {p q s t : B} {a u : p ⟶ q} (e : a ≅ u) {x y : p ⟶ s}
    {x' y' : q ⟶ t} {w : s ⟶ t} {P : a ≫ x' ≅ x ≫ w} {m : u ≫ y' ≅ y ≫ w}
    {σ : 𝟙 p ≫ x ⟶ y} {σ' : 𝟙 q ≫ x' ⟶ y'}
    (h : SquareComm (pasteNat (ρ_ u ≪≫ e.symm ≪≫ (λ_ a).symm) P) m σ σ') :
    SquareComm P (whiskerRightIso e y' ≪≫ m) ((λ_ x).inv ≫ σ) ((λ_ x').inv ≫ σ') := by
  unfold SquareComm at *
  simp only [Iso.trans_hom, whiskerRightIso_hom, pasteNat, Iso.symm_hom, whiskerLeftIso_hom]
    at h ⊢
  calc
    _ = a ◁ (λ_ x').inv ≫ (a ◁ σ' ≫ e.hom ▷ y') ≫ m.hom := by
      rw [Bicategory.whiskerLeft_comp]; simp only [Category.assoc]
    _ = a ◁ (λ_ x').inv ≫ e.hom ▷ (𝟙 q ≫ x') ≫ (u ◁ σ' ≫ m.hom) := by
      rw [whisker_exchange]; simp only [Category.assoc]
    _ = 𝟙 _ ⊗≫ (e.hom ≫ e.inv) ▷ x' ⊗≫ P.hom ⊗≫ σ ▷ w ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- A square at an identity from its two legs. -/
theorem eq_of_unit_legs {p q : B} {χ : p ⟶ q} {J : p ⟶ p} {I : q ⟶ q} {εJ : J ≅ 𝟙 p}
    {i : 𝟙 q ⟶ I} {n : J ≫ χ ≅ χ ≫ I}
    (h : εJ.inv ▷ χ ≫ n.hom = (λ_ χ ≪≫ (ρ_ χ).symm).hom ≫ χ ◁ i) :
    n.hom = εJ.hom ▷ χ ≫ (λ_ χ).hom ≫ (ρ_ χ).inv ≫ χ ◁ i := by
  rw [← cancel_epi (εJ.inv ▷ χ), h]
  simp

/-- The side out of an identity, for images of identities. -/
theorem squareComm_unit_side {D : Type u₁} [Bicategory.{w₁, v₁} D] (F : D ⥤ᵖ B) {p q : D}
    {a : p ⟶ q} {I : q ⟶ q} (ε : I ≅ 𝟙 q) {P R R' : B} {r : P ⟶ R'} {L L₂ : R' ⟶ R}
    {J : R ⟶ R} {χc : R ⟶ F.obj q} {χQ : P ⟶ F.obj p} (εJ : J ≅ 𝟙 R) (mc : L₂ ≅ L ≫ J)
    {s : L ⟶ L₂} (hs : s = (ρ_ L).inv ≫ L ◁ εJ.inv ≫ mc.inv)
    {n : J ≫ χc ≅ χc ≫ F.map I}
    (hn : n.hom = εJ.hom ▷ χc ≫ (λ_ χc).hom ≫ (ρ_ χc).inv ≫
      χc ◁ ((F.mapId q).inv ≫ F.map₂ ε.inv))
    (ω : (r ≫ L) ≫ χc ≅ χQ ≫ F.map a) {t : r ≫ L ≅ r ≫ L₂} (ht : t.hom = r ◁ s) :
    SquareComm ω
      (whiskerRightIso t (χc ≫ F.map (𝟙 q)) ≪≫
        pasteNat
          (whiskerRightIso (whiskerLeftIso r mc ≪≫ (α_ _ _ _).symm) χc ≪≫ sqVPaste ω n ≪≫
            whiskerLeftIso χQ (F.mapComp a I).symm)
          (F.mapSquare (ρ_ (a ≫ I) ≪≫ ((ρ_ a).symm ≪≫ whiskerLeftIso a ε.symm).symm ≪≫
            (λ_ a).symm)))
      ((ρ_ χQ).inv ≫ χQ ◁ (F.mapId p).inv) ((ρ_ χc).inv ≫ χc ◁ (F.mapId q).inv) := by
  subst hs
  simp only [SquareComm, pasteNat, sqVPaste, Pseudofunctor.mapSquare, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, ht, hn, PrelaxFunctor.map₂Iso_hom,
    Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv]
  have hl : F.map₂ (λ_ a).inv =
      (λ_ (F.map a)).inv ≫ (F.mapId p).inv ▷ F.map a ≫ (F.mapComp (𝟙 p) a).inv := by
    rw [← cancel_epi (F.map₂ (λ_ a).hom), ← F.map₂_comp, Iso.hom_inv_id, F.map₂_id,
      F.map₂_left_unitor]
    simp
  simp [F.map₂_right_unitor, F.map₂_whisker_left, hl]
  have he : ((F.mapId q).inv ≫ F.map₂ ε.inv) ≫ F.map₂ ε.hom ≫ (F.mapId q).hom = 𝟙 _ := by
    simp [← F.map₂_comp_assoc]
  calc
    _ = 𝟙 _ ⊗≫ ((r ≫ L) ≫ χc) ◁ (F.mapId q).inv ⊗≫
          ((𝟙 _ ⊗≫ ((r ≫ L) ≫ χc) ◁ ((F.mapId q).inv ≫ F.map₂ ε.inv) ⊗≫ ω.hom ▷ F.map I ⊗≫
              χQ ◁ (F.mapComp a I).inv : (r ≫ L) ≫ χc ⟶ χQ ≫ F.map (a ≫ I)) ▷ F.map (𝟙 q) ≫
            (χQ ≫ F.map (a ≫ I)) ◁ (F.mapId q).hom) ⊗≫
          χQ ◁ (F.mapComp a I).hom ⊗≫ (χQ ≫ F.map a) ◁ (F.map₂ ε.hom ≫ (F.mapId q).hom) ⊗≫
          χQ ◁ ((λ_ (F.map a)).inv ≫ (F.mapId p).inv ▷ F.map a) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ((r ≫ L) ≫ χc) ◁ ((F.mapId q).inv ≫ (F.mapId q).hom) ⊗≫
          (((r ≫ L) ≫ χc) ◁ ((F.mapId q).inv ≫ F.map₂ ε.inv) ≫ ω.hom ▷ F.map I) ⊗≫
          χQ ◁ ((F.mapComp a I).inv ≫ (F.mapComp a I).hom) ⊗≫
          (χQ ≫ F.map a) ◁ (F.map₂ ε.hom ≫ (F.mapId q).hom) ⊗≫
          χQ ◁ ((λ_ (F.map a)).inv ≫ (F.mapId p).inv ▷ F.map a) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ω.hom ⊗≫ (χQ ≫ F.map a) ◁
            (((F.mapId q).inv ≫ F.map₂ ε.inv) ≫ F.map₂ ε.hom ≫ (F.mapId q).hom) ⊗≫
          χQ ◁ ((λ_ (F.map a)).inv ≫ (F.mapId p).inv ▷ F.map a) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Iso.inv_hom_id, whisker_exchange]; bicategory
    _ = _ := by rw [he]; bicategory

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}

/-- The associativity against itself followed by acting on an identity. -/
def assocUnit (c d : C) (X : M) :
    A.assocApp c d X ≅ A.assocApp c d X ≫ (actLeft A c).map (𝟙 ((actLeft A d).obj X)) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ ((actLeft A c).mapId _).symm

/-- The cell of associativity against the side over an identity. -/
theorem omegaLeg_unit (F : ModuleTwoFunctor A A) (c d : C) (X : M) :
    SquareComm (omegaLeg (c := c) (d := d) F X)
      (whiskerRightIso (whiskerLeftIso (A.assocApp c d (F.obj X))
          ((actLeft A c).map₂Iso (unitLeg (chiLeft d F) X))) _ ≪≫
        pasteNat (assocLeg F (𝟙 (A.actObj d X)))
          (F.toPseudofunctor.mapSquare
            (ρ_ _ ≪≫ (assocUnit c d X).symm ≪≫ (λ_ (A.assocApp c d X)).symm)))
      (unitLeg (chiLeft (MC.tensorObj c d) F) X).hom
      (unitLeg (chiLeft c F) (A.actObj d X)).hom := by
  refine squareComm_unit_side F.toPseudofunctor ((actLeft A c).mapId (A.actObj d X))
    ((actLeft A c).map₂Iso (F.mapId (A.actObj d X)) ≪≫ (actLeft A c).mapId _)
    ((actLeft A c).mapComp _ _) ?_ ?_ (omegaLeg F X) rfl
  · change (actLeft A c).map₂ ((ρ_ (F.χApp d X)).inv ≫ F.χApp d X ◁ (F.mapId _).inv) = _
    have h : (actLeft A c).map₂ (ρ_ (F.χApp d X)).inv =
        (ρ_ _).inv ≫ (actLeft A c).map (F.χApp d X) ◁ ((actLeft A c).mapId _).inv ≫
          ((actLeft A c).mapComp _ _).inv := by
      rw [← cancel_epi ((actLeft A c).map₂ (ρ_ (F.χApp d X)).hom), ← (actLeft A c).map₂_comp,
        Iso.hom_inv_id, (actLeft A c).map₂_id, (actLeft A c).map₂_right_unitor]
      simp
    simp [(actLeft A c).map₂_whisker_left, h]
  · have h := LegsComm.inv ((((F.toPseudofunctor.comp (actLeft A c)).mapId (A.actObj d X))))
      ((((actLeft A c).comp F.toPseudofunctor).mapId (A.actObj d X)))
      ((chiLeft c F).legsComm_mapId (A.actObj d X))
    unfold LegsComm at h
    exact eq_of_unit_legs h

namespace ModuleMerge

variable {K : Type} [Mul K] (W : ModuleMerge A K) (c d : C)

/-- The square of the associativity. -/
def assocSq (a : Pointed W.mergeData.T) (i : K) :
    A.assocApp c d a.obj ≫
        ((W.endo c).pointedObj ((W.endo d).pointedObj a)).pt i ≅
      ((W.endo (MC.tensorObj c d)).pointedObj a).pt i ≫
        (W.F i).map (A.assocApp c d a.obj) :=
  whiskerRightIso (assocUnit c d a.obj) _ ≪≫
    pasteNat (assocSide ((W.endo d).ptLift a i)) (omegaLeg (W.F i) a.obj)

/-- The associativity as a 1-morphism of pointed objects. -/
def assocPointed (a : Pointed W.mergeData.T) :
    (W.endo (MC.tensorObj c d)).pointedObj a ⟶
      (W.endo c).pointedObj ((W.endo d).pointedObj a) :=
  ⟨A.assocApp c d a.obj, W.assocSq c d a⟩

/-- The step out of a merged pair over the associativity. -/
theorem assocStep_cube (a : Pointed W.mergeData.T) (i h : K) :
    SquareComm
      (pasteNat (omegaLeg (W.F h) a.obj) ((W.F h).toPseudofunctor.mapSquare (W.assocSq c d a i)))
      (pasteNat (assocSide (liftMapUnit (chiLeft d (W.F h)) ((W.endo d).ptLift a i)))
        (pasteNat (assocLeg (W.F h) ((W.F i).χApp d a.obj))
          ((W.F h).toPseudofunctor.mapSquare (omegaLeg (W.F i) a.obj))))
      (liftMapUnit (chiLeft (MC.tensorObj c d) (W.F h))
        ((W.endo (MC.tensorObj c d)).ptLift a i)).hom
      (liftMapUnit (chiLeft c (W.F h))
        ((W.endo c).ptLift ((W.endo d).pointedObj a) i)).hom := by
  have h₀ := assoc_cube_liftMap (W.F h) (nd := (W.endo d).ptLift a i)
    (n := (W.endo (MC.tensorObj c d)).ptLift a i)
    (n' := (W.endo c).ptLift ((W.endo d).pointedObj a) i)
    (su := ρ_ _ ≪≫ (assocUnit c d a.obj).symm ≪≫ (λ_ _).symm)
    (sv := omegaLeg (W.F i) a.obj) (sx := W.assocSq c d a i)
    (squareComm_unit_paste (assocUnit c d a.obj) _)
  have hs : LegsComm (assocSide (c := c) (liftMapUnit (chiLeft d (W.F h)) ((W.endo d).ptLift a i)))
      (assocSide (liftMap (actLeft A d) (chiLeft d (W.F h)) ((W.endo d).ptLift a i)))
      (A.assocApp c d ((W.F h).obj a.obj) ◁
        (actLeft A c).map₂ (unitLeg (chiLeft d (W.F h)) a.obj).hom) (𝟙 _) := by
    have hm := (actLeft A c).mapSquare_legsComm
      (liftMapUnit_legs (chiLeft d (W.F h)) ((W.endo d).ptLift a i))
    rw [(actLeft A c).map₂_id] at hm
    exact LegsComm.sqVPaste_left_id _ hm
  exact ((omegaLeg_unit (W.F h) c d a.obj).whiskerRight _).comp
    (SquareComm.of_split_legs (r := 𝟙 _) (Category.comp_id _)
      (sqPaste2_legs (LegsComm.trans_left _ _) (LegsComm.refl _))
      (sqPaste2_legs hs (LegsComm.refl _)) h₀)

/-- The associativity respects the merging cells. -/
theorem mem_assocPointed (a : W.mergeData.Equivariant) :
    MergeData.Mem ((W.endo (MC.tensorObj c d)).obj a) ((W.endo c).obj ((W.endo d).obj a))
      (W.assocPointed c d a.toPointed) := by
  intro i h u p
  have h₀ : SquareComm
      (pasteNat (ρ_ _ ≪≫ (assocUnit c d a.obj).symm ≪≫ (λ_ _).symm)
        (W.assocSq c d a.toPointed h))
      (pasteNat (assocSide ((W.endo d).ptLift a.toPointed h)) (omegaLeg (W.F h) a.obj))
      ((W.endo (MC.tensorObj c d)).ptLift a.toPointed h).hom
      ((W.endo c).ptLift ((W.endo d).pointedObj a.toPointed) h).hom :=
    squareComm_unit_paste (assocUnit c d a.obj) _
  have h₁ := W.assocStep_cube c d a.toPointed i h
  have hω := omegaLeg_comp (W.F i) (W.F h) (c := c) (d := d) a.obj
  replace h₁ := (congrArg (fun z => SquareComm _ (pasteNat _ z) _ _) hω.symm).mp h₁
  have hpath := cube_liftPaste (actLeft A (MC.tensorObj c d)) (actLeft A c)
    (cube_liftPaste (actLeft A (MC.tensorObj c d)) (actLeft A c) h₀ h₁ (assocSide_mapComp _ _))
    (transformation_assoc_cube (W.m p) c d a.obj) (assocSide_mapComp _ _)
  have hμ : SquareComm (assocSide (c := c) ((W.endo d).pathLift a.toPointed p))
      (assocSide ((W.endo d).ptLift a.toPointed u))
      ((actLeft A (MC.tensorObj c d)).map₂ (a.μ p).hom)
      ((actLeft A c).map₂ ((W.endo d).imageμ a p).hom) :=
    (SquareComm.of_legsComm (A.assocIdNat_legsComm c d (a.μ p).hom)).sqVPaste
      (SquareComm.map (actLeft A c) ((W.endo d).imageμ_lift a p))
  exact squareComm_of_unit_paste (assocUnit c d a.obj)
    (hpath.comp (hμ.whiskerRight (omegaLeg (W.F u) a.obj)))

end ModuleMerge

end HigherFusion.Reduction
