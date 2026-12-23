/-
The transformation from a free module 2-functor to a composite with a free one.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.FreeMap
import Canon.HigherFusion.FusionTwo.ModuleComposite

/-!
# The comparison of free module 2-functors under a module 2-functor

For a module 2-functor `F : A → B` and an object `x`, the 1-morphisms `χ_{c,x}` form a
transformation from `free (F x)` to `free x` followed by `F`. Its comparison at `(c, d)` is the
inverse square of `ω_{c,d,x}`.

* `HigherFusion.ModuleTwoFunctor.evalTrans`: the transformation.
* `HigherFusion.ModuleTwoFunctor.evalComparison`: the comparison.
* `HigherFusion.ModuleTwoFunctor.evalSquare_naturality`: it is a modification.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

namespace ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ActionData MC M)
  {a b a' b' : C} {x y x' y' : M} {p : a ⟶ a'} {p' : b ⟶ b'} {f : a ⟶ b} {f' : a' ⟶ b'}
  {q : x ⟶ x'} {q' : y ⟶ y'} {g : x ⟶ y} {g' : x' ⟶ y'}

/-- Changing the module leg under the action changes that of the square. -/
theorem actNat_firstLegRight {q₀ : x ⟶ x'} (s : q₀ ≅ q) (σ : p ≫ f' ≅ f ≫ p')
    (τ : q ≫ g' ≅ g ≫ q') :
    whiskerRightIso (A.actHomIso (Iso.refl p) s) _ ≪≫ A.actNat σ τ =
      A.actNat σ (whiskerRightIso s g' ≪≫ τ) := by
  ext
  change A.act.map₂ (𝟙 p ×ₘ s.hom) ▷ A.act.map (f' ×ₘ g') ≫
      (A.act.mapComp (p ×ₘ q) (f' ×ₘ g')).inv ≫ A.act.map₂ (σ.hom ×ₘ τ.hom) ≫
        (A.act.mapComp (f ×ₘ g) (p' ×ₘ q')).hom =
    (A.act.mapComp (p ×ₘ q₀) (f' ×ₘ g')).inv ≫ A.act.map₂ (σ.hom ×ₘ (s.hom ▷ g' ≫ τ.hom)) ≫
        (A.act.mapComp (f ×ₘ g) (p' ×ₘ q')).hom
  have w := A.act.map₂_whisker_right (f := p ×ₘ q₀) (g := p ×ₘ q) (𝟙 p ×ₘ s.hom) (f' ×ₘ g')
  rw [← cancel_epi (A.act.mapComp (p ×ₘ q₀) (f' ×ₘ g')).hom, Iso.hom_inv_id_assoc,
    ← reassoc_of% w, ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp) rfl

end ActionData

section Core

variable {D : Type*} [Bicategory D] {o₁ o₂ o₃ q₁ q₂ q₃ : D} {χ : o₁ ⟶ q₁} {χ₂ : o₂ ⟶ q₂}
  {χ₃ : o₃ ⟶ q₃}

/-- Squares with changed legs respect composites if the squares do. -/
theorem core_changeLeg_comp {L L₁ L₂ : o₁ ⟶ o₃} {R R₂ : q₁ ⟶ q₃} {P P₀ : o₁ ⟶ o₂}
    {Q Q₀ : o₂ ⟶ o₃} {S : q₁ ⟶ q₂} {S' : q₂ ⟶ q₃} (X : L ⟶ L₁) (n₀ : L₁ ≫ χ₃ ≅ χ ≫ R)
    (n₂ : L₂ ≫ χ₃ ≅ χ ≫ R₂) (a : L₁ ⟶ L₂) (b : R ⟶ R₂) (mc : L₂ ⟶ P ≫ Q) (rc : R₂ ⟶ S ≫ S')
    (nf : P ≫ χ₂ ≅ χ ≫ S) (ng : Q ≫ χ₃ ≅ χ₂ ≫ S') (s : L ⟶ P₀ ≫ Q₀) (ef : P₀ ⟶ P)
    (eg : Q₀ ⟶ Q) (r : R ⟶ S ≫ S') (hn : a ▷ χ₃ ≫ n₂.hom = n₀.hom ≫ χ ◁ b)
    (h : n₂.hom ≫ χ ◁ rc = mc ▷ χ₃ ≫ (α_ _ _ _).hom ≫ P ◁ ng.hom ≫ (α_ _ _ _).inv ≫
      nf.hom ▷ S' ≫ (α_ _ _ _).hom)
    (hs : X ≫ a ≫ mc = s ≫ ef ▷ Q₀ ≫ P ◁ eg) (hr : r = b ≫ rc) :
    (X ▷ χ₃ ≫ n₀.hom) ≫ χ ◁ r = s ▷ χ₃ ≫ (α_ _ _ _).hom ≫ P₀ ◁ (eg ▷ χ₃ ≫ ng.hom) ≫
      (α_ _ _ _).inv ≫ (ef ▷ χ₂ ≫ nf.hom) ▷ S' ≫ (α_ _ _ _).hom := by
  rw [hr, Category.assoc, Bicategory.whiskerLeft_comp, ← reassoc_of% hn, h,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, hs]
  calc
    _ = 𝟙 _ ⊗≫ s ▷ χ₃ ⊗≫ (ef ▷ (Q₀ ≫ χ₃) ≫ P ◁ (eg ▷ χ₃ ≫ ng.hom)) ⊗≫
          nf.hom ▷ S' ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Core

namespace ModuleTwoFunctor

open ActionData ModuleTwoCategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B) (x : M)

/-- The leg of the naturality of `χ` at an identity. -/
def evalLeg {c d : C} (f : c ⟶ d) :
    B.actHom f (𝟙 (F.obj x)) ≅ B.actHom f (F.map (𝟙 x)) :=
  B.actHomIso (Iso.refl f) (F.mapId x).symm

/-- The square of `χ` at a 1-morphism and the identity of `x`. -/
def evalNat {c d : C} (f : c ⟶ d) : B.actHom f (𝟙 (F.obj x)) ≫ F.χApp d x ≅
    F.χApp c x ≫ F.map (A.actHom f (𝟙 x)) :=
  whiskerRightIso (F.evalLeg x f) _ ≪≫ F.χNat f (𝟙 x)

/-- The underlying transformation. -/
def evalTrans : (B.freeFunctor (F.obj x)).toPseudofunctor ⟶
    ((A.freeFunctor x).comp F).toPseudofunctor where
  app c := F.χApp c x
  naturality f := F.evalNat x f
  naturality_naturality {c d f f'} θ := by
    have h := F.χ.naturality_naturality (f := f ×ₘ 𝟙 x) (g := f' ×ₘ 𝟙 x) (θ ×ₘ 𝟙 (𝟙 x))
    change B.act.map₂ (θ ×ₘ 𝟙 (𝟙 (F.obj x))) ▷ F.χApp d x ≫
        B.act.map₂ (𝟙 f' ×ₘ (F.mapId x).inv) ▷ F.χApp d x ≫ (F.χNat f' (𝟙 x)).hom =
      (B.act.map₂ (𝟙 f ×ₘ (F.mapId x).inv) ▷ F.χApp d x ≫ (F.χNat f (𝟙 x)).hom) ≫
        F.χApp c x ◁ F.map₂ (A.act.map₂ (θ ×ₘ 𝟙 (𝟙 x)))
    change B.act.map₂ (θ ×ₘ F.map₂ (𝟙 (𝟙 x))) ▷ F.χApp d x ≫ (F.χNat f' (𝟙 x)).hom =
      (F.χNat f (𝟙 x)).hom ≫ F.χApp c x ◁ F.map₂ (A.act.map₂ (θ ×ₘ 𝟙 (𝟙 x))) at h
    rw [Category.assoc, ← h, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      ← PrelaxFunctor.map₂_comp, ← PrelaxFunctor.map₂_comp]
    simp
  naturality_id c := by
    have h : (F.χNat (𝟙 c) (𝟙 x)).hom ≫
        F.χApp c x ◁ (F.map₂ (A.act.mapId (c, x)).hom ≫ (F.mapId _).hom) =
      (B.act.map₂ (𝟙 (𝟙 c) ×ₘ (F.mapId x).hom) ≫ (B.act.mapId (c, F.obj x)).hom) ▷
          F.χApp c x ≫ (λ_ _).hom ≫ (ρ_ _).inv := F.χ.naturality_id (c, x)
    change (B.act.map₂ (𝟙 (𝟙 c) ×ₘ (F.mapId x).inv) ▷ F.χApp c x ≫
          (F.χNat (𝟙 c) (𝟙 x)).hom) ≫
        F.χApp c x ◁ (F.map₂ ((A.freePseudofunctor x).mapId c).hom ≫ (F.mapId _).hom) =
      ((B.freePseudofunctor (F.obj x)).mapId c).hom ▷ F.χApp c x ≫ (λ_ _).hom ≫ (ρ_ _).inv
    rw [freePseudofunctor_mapId, freePseudofunctor_mapId, Category.assoc]
    erw [h]
    rw [← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp_assoc]
    simp
    erw [PrelaxFunctor.map₂_id]
    simp
    rfl
  naturality_comp {c d e} f g := by
    have hn : B.act.map₂ (f := (f ≫ g) ×ₘ F.map (𝟙 x)) (g := (f ≫ g) ×ₘ F.map (𝟙 x ≫ 𝟙 x))
          (𝟙 (f ≫ g) ×ₘ F.map₂ (λ_ (𝟙 x)).inv) ▷ F.χApp e x ≫
            (F.χNat (f ≫ g) (𝟙 x ≫ 𝟙 x)).hom =
        (F.χNat (f ≫ g) (𝟙 x)).hom ≫ F.χApp c x ◁ F.map₂ (A.act.map₂
          (f := (f ≫ g) ×ₘ 𝟙 x) (g := (f ≫ g) ×ₘ (𝟙 x ≫ 𝟙 x))
          (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 x)).inv)) :=
      F.χ.naturality_naturality (f := (f ≫ g) ×ₘ 𝟙 x) (g := (f ≫ g) ×ₘ (𝟙 x ≫ 𝟙 x))
        (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 x)).inv)
    have h : (F.χNat (f ≫ g) (𝟙 x ≫ 𝟙 x)).hom ≫ F.χApp c x ◁
          (F.map₂ (A.act.mapComp (f ×ₘ 𝟙 x) (g ×ₘ 𝟙 x)).hom ≫ (F.mapComp _ _).hom) =
        (B.act.map₂ (𝟙 (f ≫ g) ×ₘ (F.mapComp (𝟙 x) (𝟙 x)).hom) ≫
            (B.act.mapComp (f ×ₘ F.map (𝟙 x)) (g ×ₘ F.map (𝟙 x))).hom) ▷ F.χApp e x ≫
          (α_ _ _ _).hom ≫ B.act.map (f ×ₘ F.map (𝟙 x)) ◁ (F.χNat g (𝟙 x)).hom ≫
          (α_ _ _ _).inv ≫ (F.χNat f (𝟙 x)).hom ▷ F.map (A.actHom g (𝟙 x)) ≫ (α_ _ _ _).hom :=
      F.χ.naturality_comp (f ×ₘ 𝟙 x) (g ×ₘ 𝟙 x)
    have e₀ : (F.mapId x).inv ≫ F.map₂ (λ_ (𝟙 x)).inv ≫ (F.mapComp (𝟙 x) (𝟙 x)).hom =
        (λ_ (𝟙 (F.obj x))).inv ≫ (F.mapId x).inv ▷ 𝟙 (F.obj x) ≫
          F.map (𝟙 x) ◁ (F.mapId x).inv := by
      rw [← cancel_epi (F.mapId x).hom, Iso.hom_inv_id_assoc]
      simp [F.map₂_iso_inv]
    refine core_changeLeg_comp _ _ _ _ _ _ _ _ _ _ _ _ _ hn h ?_ ?_
    · change B.act.map₂ (f := (f ≫ g) ×ₘ 𝟙 (F.obj x)) (g := (f ≫ g) ×ₘ F.map (𝟙 x))
            (𝟙 (f ≫ g) ×ₘ (F.mapId x).inv) ≫
          B.act.map₂ (f := (f ≫ g) ×ₘ F.map (𝟙 x)) (g := (f ≫ g) ×ₘ F.map (𝟙 x ≫ 𝟙 x))
            (𝟙 (f ≫ g) ×ₘ F.map₂ (λ_ (𝟙 x)).inv) ≫
          B.act.map₂ (f := (f ≫ g) ×ₘ F.map (𝟙 x ≫ 𝟙 x))
            (g := (f ≫ g) ×ₘ (F.map (𝟙 x) ≫ F.map (𝟙 x)))
            (𝟙 (f ≫ g) ×ₘ (F.mapComp (𝟙 x) (𝟙 x)).hom) ≫
          (B.act.mapComp (f ×ₘ F.map (𝟙 x)) (g ×ₘ F.map (𝟙 x))).hom =
        (B.act.map₂ (f := (f ≫ g) ×ₘ 𝟙 (F.obj x)) (g := (f ≫ g) ×ₘ (𝟙 (F.obj x) ≫ 𝟙 (F.obj x)))
            (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 (F.obj x))).inv) ≫
          (B.act.mapComp (f ×ₘ 𝟙 (F.obj x)) (g ×ₘ 𝟙 (F.obj x))).hom) ≫
          B.act.map₂ (f := f ×ₘ 𝟙 (F.obj x)) (g := f ×ₘ F.map (𝟙 x))
              (𝟙 f ×ₘ (F.mapId x).inv) ▷ B.act.map (g ×ₘ 𝟙 (F.obj x)) ≫
            B.act.map (f ×ₘ F.map (𝟙 x)) ◁ B.act.map₂ (f := g ×ₘ 𝟙 (F.obj x))
              (g := g ×ₘ F.map (𝟙 x)) (𝟙 g ×ₘ (F.mapId x).inv)
      have wr := B.act.map₂_whisker_right (f := f ×ₘ 𝟙 (F.obj x)) (g := f ×ₘ F.map (𝟙 x))
        (𝟙 f ×ₘ (F.mapId x).inv) (g ×ₘ 𝟙 (F.obj x))
      have wl := B.act.map₂_whisker_left (f ×ₘ F.map (𝟙 x)) (g := g ×ₘ 𝟙 (F.obj x))
        (h := g ×ₘ F.map (𝟙 x)) (𝟙 g ×ₘ (F.mapId x).inv)
      rw [← cancel_mono (B.act.mapComp (f ×ₘ F.map (𝟙 x)) (g ×ₘ F.map (𝟙 x))).inv]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      refine Eq.trans ?_ (congrArg (fun t => B.act.map₂ (f := (f ≫ g) ×ₘ 𝟙 (F.obj x))
          (g := (f ≫ g) ×ₘ (𝟙 (F.obj x) ≫ 𝟙 (F.obj x)))
          (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 (F.obj x))).inv) ≫ t)
        ((congrArg₂ (· ≫ ·) wr wl).trans (by simp)))
      simp only [← PrelaxFunctor.map₂_comp]
      exact congrArg B.act.map₂ (Prod.ext (by simp) e₀)
    · change F.map₂ ((A.freePseudofunctor x).mapComp f g).hom ≫ (F.mapComp _ _).hom = _
      rw [freePseudofunctor_mapComp]
      exact (congrArg (fun t => t ≫ _) (F.map₂_comp _ _)).trans (Category.assoc _ _ _)

/-- The inverse square of `ω_{c,d,x}`. -/
def evalSquare (c d : C) :=
  (IsInverseSquare.exists_of_isEquivalence (B.isEquivalence_assocApp c d (F.obj x))
    (B.assocUnit c d (F.obj x)) (F.toPseudofunctor.mapUnitIso (A.assocUnit c d x))
    (F.ω c d x)).choose

/-- Its defining property. -/
theorem evalSquare_spec (c d : C) :
    IsInverseSquare (B.assocUnit c d (F.obj x))
      (F.toPseudofunctor.mapUnitIso (A.assocUnit c d x)) (F.ω c d x) (F.evalSquare x c d) :=
  (IsInverseSquare.exists_of_isEquivalence (B.isEquivalence_assocApp c d (F.obj x))
    (B.assocUnit c d (F.obj x)) (F.toPseudofunctor.mapUnitIso (A.assocUnit c d x))
    (F.ω c d x)).choose_spec

/-- The comparison: the inverse square, reassociated. -/
def evalComparison (c d : C) :
    (B.freeFunctor (F.obj x)).χApp c d ≫ (F.evalTrans x).app ((regular MC).actObj c d) ≅
      B.actHom (𝟙 c) ((F.evalTrans x).app d) ≫ ((A.freeFunctor x).comp F).χApp c d :=
  (F.evalSquare x c d).symm ≪≫ α_ _ _ _

/-- The squares of the comparison commute with the naturality squares. -/
theorem evalSquare_naturality {c c' d d' : C} (f : c ⟶ c') (h : d ⟶ d') :
    SquareComm
      (pasteNat (pasteNat (B.actNat (idNat f) (F.evalNat x h))
          (F.χNat f (A.actHom h (𝟙 x))))
        (F.toPseudofunctor.mapSquare (A.assoc.inv.naturality ((f ×ₘ h) ×ₘ 𝟙 x))))
      (pasteNat (B.assoc.inv.naturality ((f ×ₘ h) ×ₘ 𝟙 (F.obj x)))
        (F.evalNat x (MC.tensorHom f h)))
      (F.evalSquare x c d).hom (F.evalSquare x c' d').hom := by
  let l := F.evalLeg x (MC.tensorHom f h)
  have hω : aux2_IsoNat _ _ (F.ω c d x).hom (F.ω c' d' x).hom :=
    isoNat_changeLeg l (F.ω_naturality f h (𝟙 x))
  have e₁ : (whiskerRightIso l _ ≪≫ pasteNat (F.χNat (MC.tensorHom f h) (𝟙 x))
      (F.toPseudofunctor.mapSquare (A.assocNat f h (𝟙 x)))).hom =
    (pasteNat (F.evalNat x (MC.tensorHom f h))
      (F.toPseudofunctor.mapSquare (A.assocNat f h (𝟙 x)))).hom := pasteNat_changeLeg _ _ _
  have hl : whiskerRightIso l _ ≪≫ B.assocNat f h (F.map (𝟙 x)) =
      B.assocNat f h (𝟙 (F.obj x)) ≪≫
        whiskerLeftIso _ (B.actHomIso (Iso.refl f) (F.evalLeg x h)) := by
    refine Eq.trans ?_ (naturality_changeLeg B.assoc.hom
      (Iso.prod (Iso.prod (Iso.refl f) (Iso.refl h)) (F.mapId x).symm :
        ((f ×ₘ h) ×ₘ 𝟙 (F.obj x) : ((c, d), F.obj x) ⟶ ((c', d'), F.obj x)) ≅
          (f ×ₘ h) ×ₘ F.map (𝟙 x)))
    refine congrArg (fun t => whiskerRightIso t _ ≪≫ _) (Iso.ext ?_)
    refine congrArg (fun t => B.act.map₂ (f := MC.tensorHom f h ×ₘ 𝟙 (F.obj x))
      (g := MC.tensorHom f h ×ₘ F.map (𝟙 x)) (t ×ₘ (F.mapId x).inv)) ?_
    exact (MC.tensor.map₂_id (f ×ₘ h)).symm
  have e₂ : (whiskerRightIso l _ ≪≫ pasteNat (B.assocNat f h (F.map (𝟙 x)))
      (pasteNat (B.actNat (idNat f) (F.χNat h (𝟙 x))) (F.χNat f (A.actHom h (𝟙 x))))).hom =
    (pasteNat (B.assocNat f h (𝟙 (F.obj x)))
      (pasteNat (B.actNat (idNat f) (F.evalNat x h)) (F.χNat f (A.actHom h (𝟙 x))))).hom := by
    rw [pasteNat_changeLeg, hl, pasteNat_middleLeg, Iso.ext (pasteNat_changeLeg _ _ _),
      B.toActionData.actNat_firstLegRight]
    rfl
  exact IsInverseSquare.cube (B.isEquivalence_assocApp c d (F.obj x)) (F.evalSquare_spec x c d)
    (F.evalSquare_spec x c' d') (B.isInverseSquare_assocNat f h (𝟙 (F.obj x)))
    (IsInverseSquare.map F.toPseudofunctor (A.isInverseSquare_assocNat f h (𝟙 x)))
    (aux2_congr e₁ e₂ hω)

/-- The comparison is a modification. -/
theorem evalComparison_naturality {c c' d d' : C} (f : c ⟶ c') (h : d ⟶ d') :
    SquareComm
      (pasteNat ((B.freeFunctor (F.obj x)).χNat f h)
        ((F.evalTrans x).naturality ((regular MC).actHom f h)))
      (pasteNat (B.actNat (idNat f) ((F.evalTrans x).naturality h))
        (((A.freeFunctor x).comp F).χNat f h))
      (F.evalComparison x c d).hom (F.evalComparison x c' d').hom :=
  (SquareComm.inv _ _ (F.evalSquare_naturality x f h)).comp (SquareComm.associator_hom _ _ _)

end ModuleTwoFunctor

end HigherFusion
