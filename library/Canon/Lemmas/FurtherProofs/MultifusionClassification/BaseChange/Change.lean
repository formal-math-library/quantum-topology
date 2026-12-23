/-
Base changes of linear Gray categories along isomorphic functors.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Composite

/-!
# Base changes along isomorphic functors

* `FurtherProofs.MultifusionClassification.IsBaseChange.change`: a monoidal isomorphism of braided
  functors makes base changes along the one base changes along the other.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- Universal arrows from isomorphic functors. -/
theorem IsUniversalArrow.change {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E']
    {t t' : E ⥤ E'} (u : t ≅ t') {a : E} {s : E'} {ε : t'.obj a ⟶ s} (h : IsUniversalArrow t' ε) :
    IsUniversalArrow t (u.hom.app a ≫ ε) := fun e => by
  have h' : (fun m : e ⟶ a => t.map m ≫ u.hom.app a ≫ ε) =
      fun m => (u.app e).symm.homFromEquiv (t'.map m ≫ ε) := funext fun m => by
    simp [Iso.homFromEquiv]
  exact h' ▸ (u.app e).symm.homFromEquiv.bijective.comp (h e)

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type u₂} [Category.{v₂} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t t' : E ⥤ E'}
  [t.Braided] [t.Additive] [t.Linear k] [t'.Braided] [t'.Additive] [t'.Linear k]

/-- The isomorphisms for multiples of a change of functors. -/
theorem multipleIso_restrictOverMap (u : t ≅ t') [NatTrans.IsMonoidal u.hom]
    (Y : CentralCat.{w, u} k ι E') {i j : ι} {x y : Y.toGrayCat.hom i j} (g : x ⟶ y) (a : E) :
    (multipleIso ((restrictOverMap u).app Y) g a).hom =
      Bicategory.whiskerLeft g ((centralAct Y y).map (u.hom.app a)) := by
  have h : (centralActIso ((restrictOverMap u).app Y) y).hom.app a =
      (centralAct Y y).map (u.hom.app a) :=
    (centralActIso_hom_app ((restrictOverMap u).app Y) y a).trans ((Category.id_comp _).trans
      (congrArg (Y.toGrayCat.actRight y).map (changeIso_app u Y i a)))
  exact (Category.id_comp _).trans (congrArg (fun m : (centralAct Y y).obj (t.obj a) ⟶
    (centralAct Y y).obj (t'.obj a) => Bicategory.whiskerLeft g m) h)

/-- **Base changes along isomorphic functors.** -/
theorem IsBaseChange.change (u : t ≅ t') [NatTrans.IsMonoidal u.hom] {X : CentralCat.{w, u} k ι E}
    {Y : CentralCat.{w, u} k ι E'} {Φ : X ⟶ restricted t Y} (hΦ : IsBaseChange Φ) :
    IsBaseChange (t := t') (Y := Y) (Φ ≫ (restrictOverMap u).app Y) where
  bijective {i j x y} f g {a s} ε hε := by
    have h (η : f ⟶ g ≫ (centralAct X y).obj a) :
        coefficientMap (t := t') (Y := Y) (Φ ≫ (restrictOverMap u).app Y) ε η =
          coefficientMap Φ (u.hom.app a ≫ ε) η := by
      have h₁ := (multipleIso_comp Φ ((restrictOverMap u).app Y) g a).trans (congrArg (_ ≫ ·)
        (multipleIso_restrictOverMap u Y (((Φ.functor.fn i j).map x y).obj g) a))
      have h₂ := (congrArg (Bicategory.whiskerLeft (((Φ.functor.fn i j).map x y).obj g))
        ((centralAct Y (Φ.functor.obj i j y)).map_comp (u.hom.app a) ε)).trans
          (Bicategory.whiskerLeft_comp _ _ _)
      refine (coefficientMap_eq_multipleIso (Φ ≫ (restrictOverMap u).app Y) ε η).trans
        (Eq.trans ?_ (coefficientMap_eq_multipleIso Φ (u.hom.app a ≫ ε) η).symm)
      exact congrArg (_ ≫ ·) (((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)).trans
        (congrArg (_ ≫ ·) h₂.symm))
    exact (funext h : _ = _) ▸ hΦ.bijective f g _ (hε.change u)
  exists_retract := hΦ.exists_retract
  generates := hΦ.generates

end FurtherProofs.MultifusionClassification
