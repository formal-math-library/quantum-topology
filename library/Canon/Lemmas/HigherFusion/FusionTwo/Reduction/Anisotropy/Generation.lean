/-
1-morphisms between translates of an object of a module 2-category with a free retraction.
-/
import Canon.Lemmas.Bicategory.Monoidal.CuspExchange
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Basic
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.Extension
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.FreeRetraction
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Receive

/-!
# Generation from a free retraction

Let the identity of a module 2-category `A` over `C` be a retract of a composite `A → C → A` of
module 2-functors and let `J` be an object whose image in `C` is a retract of the unit. Then every
1-morphism `a ▷ J ⟶ c ▷ J` is a retract of some `f ▷ h`. If moreover the image of the unit in `A`
is a retract of `J` and all objects of `C` are retracts of `R₀`, all objects of `A` are retracts
of `R₀ ▷ J`.

* `HigherFusion.Reduction.FreeRetraction.exists_retract_actHom`: the 1-morphisms.
* `HigherFusion.Reduction.FreeRetraction.nonempty_pointRetraction`: the objects.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c : B}

/-- Composition with a retract on the right. -/
def retractWhiskerRight {f g : a ⟶ b} (e : Retract f g) (h : b ⟶ c) : Retract (f ≫ h) (g ≫ h) :=
  e.map (postcomp a h)

/-- Composition with a retract on the left. -/
def retractWhiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (e : Retract g h) : Retract (f ≫ g) (f ≫ h) :=
  e.map (precomp c f)

/-- The identity of a target of a composite of point retractions is a retract of the loop. -/
def retractCompPoint {u : a ⟶ b} {u' : b ⟶ a} {v : b ⟶ c} {v' : c ⟶ b}
    (e : Retract (𝟙 b) (u' ≫ u)) (e' : Retract (𝟙 c) (v' ≫ v)) :
    Retract (𝟙 c) ((v' ≫ u') ≫ u ≫ v) :=
  e'.trans ((Retract.ofIso (whiskerLeftIso v' (λ_ v).symm)).trans
    ((retractWhiskerLeft v' (retractWhiskerRight e v)).trans
      (Retract.ofIso (whiskerLeftIso v' (α_ u' u v) ≪≫ (α_ v' u' (u ≫ v)).symm))))

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction.FreeRetraction

variable {k : Type w} [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M} (R : FreeRetraction k A)

/-- The retraction at an object. -/
def component (m : M) : Retract (𝟙 m) (R.sect.trans.app m ≫ R.retr.trans.app m) where
  i := R.incl.1.as.app m
  r := R.proj.1.as.app m
  retract := congrArg (fun Γ => Γ.1.as.app m) R.incl_proj

/-- A 1-morphism is a retract of the image of its underlying one between the retractions. -/
def retractMap {p q : M} (g : p ⟶ q) :
    Retract g (R.sect.trans.app p ≫ R.free.map (R.forget.map g) ≫ R.retr.trans.app q) :=
  (Retract.ofIso (ρ_ g).symm).trans ((retractWhiskerLeft g (R.component q)).trans
    (Retract.ofIso ((α_ _ _ _).symm ≪≫
      whiskerRightIso (R.sect.trans.naturality g) (R.retr.trans.app q) ≪≫ α_ _ _ _)))

/-- The section at a translate. -/
def sectActIso (a : C) (J : M) :
    R.sect.trans.app (A.actObj a J) ≅ A.actHom (𝟙 a) (R.sect.trans.app J) ≫
      R.free.χApp a (R.forget.obj J) ≫ R.free.map (R.forget.χApp a J) :=
  (λ_ _).symm ≪≫ R.sect.comparison a J

/-- The retraction at a translate. -/
def retrActIso (c : C) (J : M) :
    (R.free.χApp c (R.forget.obj J) ≫ R.free.map (R.forget.χApp c J)) ≫
        R.retr.trans.app (A.actObj c J) ≅ A.actHom (𝟙 c) (R.retr.trans.app J) :=
  R.retr.comparison c J ≪≫ ρ_ _

variable {J : M} (l : MC.tensorUnit.unit ⟶ R.forget.obj J)
  (r : R.forget.obj J ⟶ MC.tensorUnit.unit) (e : Retract (𝟙 (R.forget.obj J)) (r ≫ l))

include e in
/-- A 1-morphism between translates of the image of `J` is a retract of a product. -/
theorem exists_retract_tensorHom {a c : C}
    (x : MC.tensorObj a (R.forget.obj J) ⟶ MC.tensorObj c (R.forget.obj J)) :
    ∃ f : a ⟶ c, Nonempty (Retract x (MC.tensorHom f (r ≫ l))) := by
  let R' := ModuleTwoCategory.regular MC
  let T := fun d : C => ModuleTwoFunctor.actRetract R' d e
  let y : MC.tensorObj a MC.tensorUnit.unit ⟶ MC.tensorObj c MC.tensorUnit.unit :=
    R'.actHom (𝟙 a) l ≫ x ≫ R'.actHom (𝟙 c) r
  have := isEquivalence_partialObj_mapFunctor MC a c
  let f : a ⟶ c := ((partialObj MC.tensor MC.tensorUnit.unit).mapFunctor a c).objPreimage y
  let i : MC.tensorHom f (𝟙 MC.tensorUnit.unit) ≅ y :=
    ((partialObj MC.tensor MC.tensorUnit.unit).mapFunctor a c).objObjPreimageIso y
  refine ⟨f, ⟨(Retract.ofIso ((λ_ x).symm ≪≫ whiskerLeftIso (𝟙 _) (ρ_ x).symm)).trans
    ((retractWhiskerRight (T a) _).trans ((retractWhiskerLeft _ (retractWhiskerLeft x (T c))).trans
      (Retract.ofIso (α_ _ _ _ ≪≫ whiskerLeftIso (R'.actHom (𝟙 a) r)
        (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso i.symm (R'.actHom (𝟙 c) l) ≪≫
          R'.actComp f (𝟙 c) (𝟙 _) l ≪≫ R'.actHomIso (ρ_ f) (λ_ l)) ≪≫
        R'.actComp (𝟙 a) f r l ≪≫ R'.actHomIso (λ_ f) (Iso.refl _)))))⟩⟩

include e in
/-- **Every 1-morphism between translates of `J` is a retract of an action.** -/
theorem exists_retract_actHom (a c : C) (g : A.actObj a J ⟶ A.actObj c J) :
    ∃ (f : a ⟶ c) (h : J ⟶ J), Nonempty (Retract g (A.actHom f h)) := by
  obtain ⟨w, ⟨i₁⟩, ⟨i₂⟩⟩ := R.forget.isEquivalence_χApp c J
  let x := (R.forget.χApp a J ≫ R.forget.map g) ≫ w
  let ix : R.forget.χApp a J ≫ R.forget.map g ≅ x ≫ R.forget.χApp c J :=
    (ρ_ _).symm ≪≫ whiskerLeftIso _ i₂.symm ≪≫ (α_ _ _ _).symm
  obtain ⟨f, ⟨t⟩⟩ := R.exists_retract_tensorHom l r e x
  let σ := A.actHom (𝟙 a) (R.sect.trans.app J)
  let ρ' := A.actHom (𝟙 c) (R.retr.trans.app J)
  let z := R.forget.obj J
  refine ⟨f, R.sect.trans.app J ≫ R.free.map (r ≫ l) ≫ R.retr.trans.app J, ⟨?_⟩⟩
  refine (R.retractMap g).trans (Retract.trans (Retract.ofIso
    (?_ : _ ≅ σ ≫ (R.free.χApp a z ≫ R.free.map x) ≫
      R.free.map (R.forget.χApp c J) ≫ R.retr.trans.app (A.actObj c J))) ?_)
  · exact whiskerRightIso (R.sectActIso a J) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso σ
      (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso
        ((R.free.mapComp _ _).symm ≪≫ R.free.map₂Iso ix ≪≫ R.free.mapComp _ _) _ ≪≫
          α_ _ _ _) ≪≫ (α_ _ _ _).symm)
  · exact (retractWhiskerLeft σ (retractWhiskerRight (retractWhiskerLeft _
      (t.map (R.free.mapFunctor _ _))) _)).trans (Retract.ofIso (whiskerLeftIso σ
        (whiskerRightIso (R.free.χNat f (r ≫ l)).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ R.retrActIso c J) ≪≫
          A.actComp f (𝟙 c) _ _ ≪≫ A.actHomIso (ρ_ f) (Iso.refl _)) ≪≫
        A.actComp (𝟙 a) f _ _ ≪≫ A.actHomIso (λ_ f) (Iso.refl _)))

/-- **All objects are retracts of a translate of `J`.** -/
theorem nonempty_pointRetraction {R₀ : C} (r₀ : ∀ c, PointRetraction R₀ c)
    (eJ : PointRetraction J (R.free.obj MC.tensorUnit.unit)) (m : M) :
    Nonempty (PointRetraction (A.actObj R₀ J) m) := by
  let Φ := R.free
  let c := R.forget.obj m
  obtain ⟨w, ⟨i₁⟩, ⟨i₂⟩⟩ := Φ.isEquivalence_χApp R₀ MC.tensorUnit.unit
  let rc := r₀ c
  let e₁ : Retract (𝟙 (A.actObj R₀ (Φ.obj MC.tensorUnit.unit)))
      (A.actHom (𝟙 R₀) eJ.back ≫ A.actHom (𝟙 R₀) eJ.point) :=
    ModuleTwoFunctor.actRetract A R₀ ⟨eJ.sec, eJ.ret, eJ.sec_ret⟩
  let ru : Retract (𝟙 (Φ.obj R₀)) (Φ.map (MC.rInv R₀) ≫ Φ.map (MC.tensorUnit.rApp R₀)) :=
    Retract.ofIso ((Φ.mapId R₀).symm ≪≫ Φ.map₂Iso (MC.rInvHomId R₀).symm ≪≫ Φ.mapComp _ _)
  let e₂ := retractCompPoint (retractCompPoint e₁ (Retract.ofIso i₂.symm)) ru
  let e₃ := retractCompPoint (retractCompPoint e₂ (ModuleTwoFunctor.mapRetract Φ rc))
    (R.component m)
  exact ⟨⟨_, _, e₃.i, e₃.r, e₃.retract⟩⟩

end HigherFusion.Reduction.FreeRetraction

end
