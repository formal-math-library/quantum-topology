/-
The unit as a 1-morphism of equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ActionHom
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.ActionFaces

/-!
# The unit respects merging

The unit `I ▷ m ⟶ m` has squares built from the unit cells of the module 2-functors, and these
respect the merging cells of equivariant objects.

* `HigherFusion.Reduction.ModuleMerge.unitPointed`: the 1-morphism of pointed objects.
* `HigherFusion.Reduction.ModuleMerge.mem_unitPointed`: it respects the merging cells.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The first step of a merged pair over the unit. -/
theorem squareComm_unit_first {p q r s t : B} {Lx : p ⟶ r} {u : p ⟶ q} {x : q ⟶ t}
    {v' : r ⟶ s} {w : s ⟶ t} {v : r ⟶ t} (N : Lx ≫ v ≅ u ≫ x) (γ : v ≅ v' ≫ w) :
    SquareComm
      (pasteNat (ρ_ u ≪≫ (λ_ u).symm)
        (N.symm ≪≫ whiskerLeftIso Lx γ ≪≫ (α_ Lx v' w).symm))
      (pasteNat N.symm (ρ_ v ≪≫ γ)) (λ_ (Lx ≫ v')).hom (λ_ x ≪≫ (ρ_ x).symm).hom := by
  simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  bicategory

/-- A later step of a merged pair over the unit. -/
theorem squareComm_unit_step {P P' Q Q' R R' R₂ : B} {u : P ⟶ Q} {v : P' ⟶ Q'} {x : Q ⟶ Q'}
    {Lx : P ⟶ P'} {χ : P ⟶ R} {χ' : P' ⟶ R'} {Fu : R ⟶ Q} {Fu' : R' ⟶ Q'} {FLx : R ⟶ R'}
    {c : R' ⟶ R₂} {d : R₂ ⟶ Q'} {FLc : R ⟶ R₂} (N : Lx ≫ v ≅ u ≫ x) (γ : u ≅ χ ≫ Fu)
    (γ' : v ≅ χ' ≫ Fu') (Nχ : Lx ≫ χ' ≅ χ ≫ FLx) (FN : FLx ≫ Fu' ≅ Fu ≫ x)
    (Fγ : Fu' ≅ c ≫ d) (mc : FLc ≅ FLx ≫ c)
    (hγ : Lx ◁ γ'.hom ≫ (pasteNat Nχ FN).hom = N.hom ≫ γ.hom ▷ x)
    {S : Fu ≫ x ≅ FLc ≫ d}
    (hS : S.hom = FN.inv ≫ FLx ◁ Fγ.hom ≫ (α_ FLx c d).inv ≫ mc.inv ▷ d)
    {l : χ ≫ FLc ≅ Lx ≫ χ' ≫ c}
    (hl : l.hom = χ ◁ mc.hom ≫ (α_ _ _ _).inv ≫ Nχ.inv ▷ c ≫ (α_ _ _ _).hom) :
    SquareComm (pasteNat (ρ_ u ≪≫ γ) S)
      (pasteNat N.symm (ρ_ v ≪≫ γ' ≪≫ whiskerLeftIso χ' Fγ ≪≫ (α_ χ' c d).symm)) l.hom
      (λ_ x ≪≫ (ρ_ x).symm).hom := by
  have key : N.inv ≫ Lx ◁ γ'.hom =
      γ.hom ▷ x ⊗≫ χ ◁ FN.inv ⊗≫ Nχ.inv ▷ Fu' ⊗≫ 𝟙 _ := by
    have hγ' : Lx ◁ γ'.hom = N.hom ≫ γ.hom ▷ x ≫ (pasteNat Nχ FN).inv := by
      rw [← reassoc_of% hγ]; simp
    rw [Iso.inv_comp_eq, hγ']
    simp only [pasteNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv]
    bicategory
  simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, hS, hl]
  calc
    _ = 𝟙 _ ⊗≫ (N.inv ≫ Lx ◁ γ'.hom) ⊗≫ (Lx ≫ χ') ◁ Fγ.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ γ.hom ▷ x ⊗≫ χ ◁ FN.inv ⊗≫ (Nχ.inv ▷ Fu' ≫ (Lx ≫ χ') ◁ Fγ.hom) ⊗≫ 𝟙 _ := by
      rw [key]; bicategory
    _ = 𝟙 _ ⊗≫ γ.hom ▷ x ⊗≫ χ ◁ FN.inv ⊗≫ (χ ≫ FLx) ◁ Fγ.hom ⊗≫ Nχ.inv ▷ (c ≫ d) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ γ.hom ▷ x ⊗≫ χ ◁ FN.inv ⊗≫ (χ ≫ FLx) ◁ Fγ.hom ⊗≫
          χ ◁ (mc.inv ≫ mc.hom) ▷ d ⊗≫ Nχ.inv ▷ (c ≫ d) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

/-- The last step of a merged pair over the unit. -/
theorem squareComm_unit_last {P P' Q Q' R S : B} {u : P ⟶ Q} {v : P' ⟶ Q'} {x : Q ⟶ Q'}
    {Lx : P ⟶ P'} {χ : P ⟶ R} {χ' : P' ⟶ S} {Fu : R ⟶ Q} {Gu : S ⟶ Q'} {θ : R ⟶ S}
    (N : Lx ≫ v ≅ u ≫ x) (γ : u ≅ χ ≫ Fu) (γ' : v ≅ χ' ≫ Gu) (n : Fu ≫ x ≅ θ ≫ Gu)
    (cmp : χ ≫ θ ≅ Lx ≫ χ')
    (h : γ.hom ▷ x ⊗≫ χ ◁ n.hom ⊗≫ cmp.hom ▷ Gu = N.inv ⊗≫ Lx ◁ γ'.hom ⊗≫ 𝟙 _) :
    SquareComm (pasteNat (ρ_ u ≪≫ γ) n) (pasteNat N.symm (ρ_ v ≪≫ γ')) cmp.hom
      (λ_ x ≪≫ (ρ_ x).symm).hom := by
  simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (N.inv ⊗≫ Lx ◁ γ'.hom ⊗≫ 𝟙 ((Lx ≫ χ') ≫ Gu)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← h]; bicategory

/-- A cube out of an identity square into an identity square. -/
theorem squareComm_of_unit_paste' {p q r s t : B} {u : p ⟶ q} {x : q ⟶ t} {x₂ : p ⟶ s}
    {y : q ⟶ t} {Ly : p ⟶ r} {v : r ⟶ t} {v' : r ⟶ s} {w : s ⟶ t} {P : u ≫ x ≅ x₂ ≫ w}
    (N : u ≫ y ≅ Ly ≫ v) (γ : v ≅ v' ≫ w) {σ : 𝟙 p ≫ x₂ ⟶ Ly ≫ v'} {σ' : x ⟶ y}
    (h : SquareComm (pasteNat (ρ_ u ≪≫ (λ_ u).symm) P) (pasteNat N (ρ_ v ≪≫ γ)) σ
      ((λ_ x ≪≫ (ρ_ x).symm).hom ≫ σ' ▷ 𝟙 t)) :
    SquareComm P (N ≪≫ whiskerLeftIso Ly γ ≪≫ (α_ Ly v' w).symm) ((λ_ x₂).inv ≫ σ) σ' := by
  unfold SquareComm at *
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at h ⊢
  calc
    _ = u ◁ (λ_ x).inv ≫ (u ◁ ((λ_ x).hom ≫ (ρ_ x).inv ≫ σ' ▷ 𝟙 t) ≫
          (α_ u y (𝟙 t)).inv ≫ N.hom ▷ 𝟙 t ≫ (α_ _ _ _).hom ≫
          Ly ◁ ((ρ_ v).hom ≫ γ.hom) ≫ (α_ _ _ _).inv) := by bicategory
    _ = _ := by rw [h]; bicategory

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}

/-- A square pasted onto the image of a left unitor. -/
theorem liftMapUnit_square (T : M ⥤ᵖ M) {p a b q s : M} {c : p ⟶ T.obj a} {f : a ⟶ b}
    {v : b ⟶ q} {g : p ⟶ s} {c' : s ⟶ T.obj b} (n : g ≫ c' ≅ c ≫ T.map f) :
    ((ρ_ c).inv ≫ c ◁ (T.mapId a).inv) ▷ T.map (f ≫ v) ≫
      (sqVPaste n.symm (T.mapSquare (λ_ (f ≫ v)))).hom =
    c ◁ (T.mapComp f v).hom ≫ (α_ _ _ _).inv ≫ n.inv ▷ T.map v ≫ (α_ _ _ _).hom := by
  simp [sqVPaste, Pseudofunctor.mapSquare, T.map₂_left_unitor]

/-- The image of a lift out of an identity leg, explicitly. -/
theorem liftMapUnit_leftUnitor_hom {L T : M ⥤ᵖ M} (χ : T.comp L ⟶ L.comp T) {X Y Q : M}
    (x : X ⟶ Y) (v : L.obj Y ⟶ Q) :
    (liftMapUnit χ (λ_ (L.map x ≫ v))).hom =
      χ.app X ◁ (T.mapComp (L.map x) v).hom ≫ (α_ _ _ _).inv ≫
        (χ.naturality x).inv ▷ T.map v ≫ (α_ _ _ _).hom := by
  exact liftMapUnit_square T (χ.naturality x)

/-- The image of the square of the unit, with its end split. -/
theorem mapSquare_unitSquare_hom {T : M ⥤ᵖ M} {p q r s t : M} {Lx : p ⟶ r} {u : p ⟶ q}
    {x : q ⟶ t} {v' : r ⟶ s} {w : s ⟶ t} {v : r ⟶ t} (N : Lx ≫ v ≅ u ≫ x) (γ : v ≅ v' ≫ w) :
    (T.mapSquare (N.symm ≪≫ whiskerLeftIso Lx γ ≪≫ (α_ Lx v' w).symm)).hom =
      (T.mapSquare N).inv ≫ T.map Lx ◁ (T.map₂Iso γ ≪≫ T.mapComp v' w).hom ≫
        (α_ _ _ _).inv ≫ (T.mapComp Lx v').inv ▷ T.map w := by
  change (T.mapComp u x).inv ≫ T.map₂ (N.inv ≫ Lx ◁ γ.hom ≫ (α_ Lx v' w).inv) ≫
    (T.mapComp (Lx ≫ v') w).hom =
      (((T.mapComp u x).inv ≫ T.map₂ N.inv) ≫ (T.mapComp Lx v).hom) ≫
        T.map Lx ◁ (T.map₂ γ.hom ≫ (T.mapComp v' w).hom) ≫
          (α_ _ _ _).inv ≫ (T.mapComp Lx v').inv ▷ T.map w
  simp [T.map₂_whisker_left, map₂_associator_inv']

/-- Pasting the unitor squares. -/
theorem pasteNat_unitors {a b c : M} (x : a ⟶ b) (y : b ⟶ c) :
    liftPaste (Pseudofunctor.id M) (λ_ x ≪≫ (ρ_ x).symm) (λ_ y ≪≫ (ρ_ y).symm) =
      λ_ (x ≫ y) ≪≫ (ρ_ (x ≫ y)).symm := by
  ext
  change ((α_ (𝟙 a) x y).inv ≫ ((λ_ x).hom ≫ (ρ_ x).inv) ▷ y ≫ (α_ x (𝟙 b) y).hom ≫
    x ◁ ((λ_ y).hom ≫ (ρ_ y).inv) ≫ (α_ x y (𝟙 c)).inv) ≫ 𝟙 (x ≫ y) ▷ 𝟙 c =
      (λ_ (x ≫ y)).hom ≫ (ρ_ (x ≫ y)).inv
  bicategory

namespace ModuleMerge

variable {K : Type} [Mul K] (W : ModuleMerge A K)

/-- The square of the unit. -/
def unitSq (a : Pointed W.mergeData.T) (i : K) :
    A.unitApp a.obj ≫ a.pt i ≅
      ((W.endo MC.tensorUnit.unit).pointedObj a).pt i ≫ (W.F i).map (A.unitApp a.obj) :=
  (A.unitNat (a.pt i)).symm ≪≫ whiskerLeftIso _ ((W.F i).γ a.obj) ≪≫ (α_ _ _ _).symm

/-- The unit as a 1-morphism of pointed objects. -/
def unitPointed (a : Pointed W.mergeData.T) :
    (W.endo MC.tensorUnit.unit).pointedObj a ⟶ a :=
  ⟨A.unitApp a.obj, W.unitSq a⟩

/-- The squares of the unit along composites. -/
theorem unitNat_symm_mapComp {X Y Z : M} (x : X ⟶ Y) (y : Y ⟶ Z) :
    SquareComm (pasteNat (A.unitNat x).symm (A.unitNat y).symm) (A.unitNat (x ≫ y)).symm
      ((actLeft A MC.tensorUnit.unit).mapComp x y).inv
      ((Pseudofunctor.id M).mapComp x y).inv := by
  rw [actLeft_mapComp_inv, ← sqVPaste_symm]
  refine SquareComm.of_legsComm (n := sqVPaste (A.unitNat x) (A.unitNat y)) ?_
  change _ = _ ≫ A.unitApp X ◁ 𝟙 (x ≫ y)
  simpa using A.toActionData.unitNat_comp x y

/-- The unit respects the merging cells. -/
theorem mem_unitPointed (a : W.mergeData.Equivariant) :
    MergeData.Mem ((W.endo MC.tensorUnit.unit).obj a) a (W.unitPointed a.toPointed) := by
  intro i h u p
  let I := MC.tensorUnit.unit
  have h₀ : SquareComm
      (pasteNat (ρ_ (A.unitApp a.obj) ≪≫ (λ_ _).symm) (W.unitSq a.toPointed h))
      (pasteNat (A.unitNat (a.pt h)).symm (ρ_ _ ≪≫ (W.F h).γ a.obj))
      ((W.endo I).ptLift a.toPointed h).hom (λ_ (a.pt h) ≪≫ (ρ_ _).symm).hom :=
    squareComm_unit_first _ _
  have h₁ : SquareComm
      (pasteNat (ρ_ _ ≪≫ (W.F h).γ a.obj)
        ((W.F h).toPseudofunctor.mapSquare (W.unitSq a.toPointed i)))
      (pasteNat (A.unitNat ((W.F h).map (a.pt i))).symm
        (ρ_ _ ≪≫ ModuleTwoFunctor.compγ (W.F i) (W.F h) a.obj))
      (liftMapUnit (chiLeft I (W.F h)) ((W.endo I).ptLift a.toPointed i)).hom
      (λ_ ((W.F h).map (a.pt i)) ≪≫ (ρ_ _).symm).hom :=
    squareComm_unit_step _ _ ((W.F h).γ ((W.F i).obj a.obj)) ((W.F h).χNat (𝟙 I) (a.pt i))
      ((W.F h).toPseudofunctor.mapSquare (A.unitNat (a.pt i)))
      ((W.F h).toPseudofunctor.map₂Iso ((W.F i).γ a.obj) ≪≫ (W.F h).mapComp _ _)
      ((W.F h).mapComp _ _) ((W.F h).γ_naturality (a.pt i))
      (mapSquare_unitSquare_hom _ _)
      (liftMapUnit_leftUnitor_hom (chiLeft I (W.F h)) (a.pt i) ((W.F i).χApp I a.obj))
  have h₂ : SquareComm
      (pasteNat (ρ_ _ ≪≫ ModuleTwoFunctor.compγ (W.F i) (W.F h) a.obj)
        ((W.m p).trans.naturality (A.unitApp a.obj)))
      (pasteNat (A.unitNat ((W.m p).trans.app a.obj)).symm (ρ_ _ ≪≫ (W.F u).γ a.obj))
      ((W.m p).comparison I a.obj).hom
      (λ_ ((W.m p).trans.app a.obj) ≪≫ (ρ_ _).symm).hom :=
    squareComm_unit_last _ _ _ _ _ ((W.m p).unit_axiom a.obj)
  have hpath := cube_liftPaste (actLeft A I) (Pseudofunctor.id M)
    (cube_liftPaste (actLeft A I) (Pseudofunctor.id M) h₀ h₁ (unitNat_symm_mapComp _ _)) h₂
    (unitNat_symm_mapComp _ _)
  erw [pasteNat_unitors, pasteNat_unitors] at hpath
  have hμ : SquareComm (A.unitNat (W.mergeData.prodPath a.toPointed p)).symm
      (A.unitNat (a.pt u)).symm ((actLeft A I).map₂ (a.μ p).hom) (a.μ p).hom :=
    SquareComm.of_legsComm
      (A.unit.hom.naturality_naturality (f := W.mergeData.prodPath a.toPointed p) (g := a.pt u)
        (a.μ p).hom)
  exact squareComm_of_unit_paste' _ _ (hpath.comp (hμ.whiskerRight _))

end ModuleMerge

end HigherFusion.Reduction
