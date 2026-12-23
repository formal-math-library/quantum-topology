/-
Base changes of linear Gray categories compose with weak equivalences on both sides.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Cone

/-!
# Composites of base changes and weak equivalences

A strict functor over `E` acts on the 2-morphisms into multiples of 1-morphisms, functorially in
the strict functor.  If it is a weak equivalence, this action is bijective.  Hence a base change
stays one after composition with weak equivalences of its source and of its target.

* `FurtherProofs.MultifusionClassification.IsBaseChange.comp`: composites with weak equivalences
  of the target.
* `FurtherProofs.MultifusionClassification.IsBaseChange.comp_left`: composites with weak
  equivalences of the source.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- A strict functor on a whiskered 2-morphism. -/
@[reassoc]
theorem map_whiskerLeft_eqToHom {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {F : B → C}
    (Φ : LinearTwoFun B C F) {x y z : B} (p : x ⟶ y) {q q' : y ⟶ z} (θ : q ⟶ q') :
    (Φ.map x z).map (Bicategory.whiskerLeft p θ) ≫ eqToHom (Φ.map_comp p q') =
      eqToHom (Φ.map_comp p q) ≫
        Bicategory.whiskerLeft ((Φ.map x y).obj p) ((Φ.map y z).map θ) := by
  simp [Φ.map_whiskerLeft]

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

section

variable {X Y Z : CentralCat.{w, u} k ι E} (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) {i j : ι}

/-- A component of the isomorphism between the actions. -/
theorem centralActIso_hom_app (x : X.toGrayCat.hom i j) (a : E) : (centralActIso Φ x).hom.app a =
    eqToHom (Functor.congr_obj (Φ.functor.actRight_comp_fn x) _) ≫
      (Y.toGrayCat.actRight (Φ.functor.obj i j x)).map ((Φ.compat.iso i).hom.app a) :=
  congrArg (· ≫ (Y.toGrayCat.actRight (Φ.functor.obj i j x)).map ((Φ.compat.iso i).hom.app a))
    (eqToHom_app (congrArg (X.central.fn i ⋙ ·) (Φ.functor.actRight_comp_fn x)) a)

/-- The isomorphism between the actions of a composite. -/
theorem centralActIso_comp (x : X.toGrayCat.hom i j) (a : E) :
    (centralActIso (Φ ≫ Ψ) x).hom.app a =
      ((Ψ.functor.fn i j).map _ _).map ((centralActIso Φ x).hom.app a) ≫
        (centralActIso Ψ (Φ.functor.obj i j x)).hom.app a := by
  let R := Z.toGrayCat.actRight (Ψ.functor.obj i j (Φ.functor.obj i j x))
  let G := (Ψ.functor.fn i j).map (Φ.functor.obj i j x) (Φ.functor.obj i j x)
  have h := (eqToHom (Ψ.functor.actRight_comp_fn (Φ.functor.obj i j x))).naturality
    ((Φ.compat.iso i).hom.app a)
  rw [eqToHom_app, eqToHom_app] at h
  refine (centralActIso_hom_app (Φ ≫ Ψ) x a).trans
    ((congrArg (fun t => eqToHom _ ≫ R.map t) (CentralCat.comp_app Φ Ψ i a)).trans ?_)
  refine Eq.trans ?_ (congrArg₂ (fun s t => G.map s ≫ t) (centralActIso_hom_app Φ x a)
    (centralActIso_hom_app Ψ (Φ.functor.obj i j x) a)).symm
  refine (congrArg (eqToHom _ ≫ ·) ((R.map_comp _ _).trans
    (congrArg₂ (· ≫ ·) (eqToHom_map R _) (R.map_comp _ _)))).trans
      ((eqToHom_trans_assoc _ _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (· ≫ _) ((G.map_comp _ _).trans
    (congrArg (· ≫ _) (eqToHom_map G _)))).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (eqToHom _ ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))))).symm
  exact (eqToHom_trans_assoc _ _ _).symm

/-- A strict functor over `E` on the multiples of a 1-morphism. -/
def multipleIso {x y : X.toGrayCat.hom i j} (g : x ⟶ y) (a : E) :
    ((Φ.functor.fn i j).map x y).obj (g ≫ (centralAct X y).obj a) ≅
      ((Φ.functor.fn i j).map x y).obj g ≫ (centralAct Y (Φ.functor.obj i j y)).obj a :=
  eqToIso ((Φ.functor.fn i j).map_comp _ _) ≪≫
    Bicategory.whiskerLeftIso (((Φ.functor.fn i j).map x y).obj g) ((centralActIso Φ y).app a)

/-- The isomorphisms for multiples of a composite. -/
theorem multipleIso_comp {x y : X.toGrayCat.hom i j} (g : x ⟶ y) (a : E) :
    (multipleIso (Φ ≫ Ψ) g a).hom = ((Ψ.functor.fn i j).map _ _).map (multipleIso Φ g a).hom ≫
      (multipleIso Ψ (((Φ.functor.fn i j).map x y).obj g) a).hom := by
  have h := map_whiskerLeft_eqToHom (Ψ.functor.fn i j) (((Φ.functor.fn i j).map x y).obj g)
    ((centralActIso Φ y).hom.app a)
  unfold multipleIso
  simp only [Iso.trans_hom, eqToIso.hom, Bicategory.whiskerLeftIso_hom, Iso.app_hom,
    CategoryTheory.Functor.map_comp, Category.assoc, eqToHom_map]
  rw [reassoc_of% h, ← Bicategory.whiskerLeft_comp, eqToHom_trans_assoc]
  exact congrArg (fun t => eqToHom _ ≫ Bicategory.whiskerLeft _ t) (centralActIso_comp Φ Ψ y a)

/-- The isomorphisms for multiples are natural. -/
theorem multipleIso_naturality {x y : X.toGrayCat.hom i j} (g : x ⟶ y) {a b : E} (m : a ⟶ b) :
    ((Φ.functor.fn i j).map x y).map (Bicategory.whiskerLeft g ((centralAct X y).map m)) ≫
      (multipleIso Φ g b).hom = (multipleIso Φ g a).hom ≫
        Bicategory.whiskerLeft _ ((centralAct Y (Φ.functor.obj i j y)).map m) := by
  have h := (centralActIso Φ y).hom.naturality m
  unfold multipleIso
  simp only [Iso.trans_hom, eqToIso.hom, Bicategory.whiskerLeftIso_hom, Iso.app_hom,
    Category.assoc]
  rw [← Bicategory.whiskerLeft_comp, ← h, map_whiskerLeft_eqToHom_assoc,
    ← Bicategory.whiskerLeft_comp]
  rfl

end

variable {E' : Type u₂} [Category.{v₂} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] {t : E ⥤ E'} [t.Braided] [t.Additive] [t.Linear k]
  {X : CentralCat.{w, u} k ι E} {Y Z : CentralCat.{w, u} k ι E'} {i j : ι}

/-- The isomorphisms for multiples of a restriction. -/
theorem multipleIso_restrictHom (Ψ : Y ⟶ Z) {x y : Y.toGrayCat.hom i j} (g : x ⟶ y) (a : E) :
    (multipleIso (restrictHom t Ψ) g a).hom = (multipleIso Ψ g (t.obj a)).hom := by
  have h : (centralActIso (restrictHom t Ψ) y).hom.app a =
      (centralActIso Ψ y).hom.app (t.obj a) :=
    (centralActIso_hom_app (restrictHom t Ψ) y a).trans
      ((congrArg (fun m => eqToHom _ ≫ (Z.toGrayCat.actRight (Ψ.functor.obj i j y)).map m)
        (restrictIso_app t Ψ i a)).trans (centralActIso_hom_app Ψ y (t.obj a)).symm)
  exact congrArg (fun m => eqToHom ((Ψ.functor.fn i j).map_comp _ _) ≫
    Bicategory.whiskerLeft (((Ψ.functor.fn i j).map x y).obj g) m) h

/-- The map on 2-morphisms with coefficients. -/
theorem coefficientMap_eq_multipleIso (Φ : X ⟶ restricted t Y) {x y : X.toGrayCat.hom i j}
    {f g : x ⟶ y} {a : E} {s : E'} (ε : t.obj a ⟶ s) (η : f ⟶ g ≫ (centralAct X y).obj a) :
    coefficientMap Φ ε η = ((Φ.functor.fn i j).map x y).map η ≫ (multipleIso Φ g a).hom ≫
      Bicategory.whiskerLeft (((Φ.functor.fn i j).map x y).obj g)
        ((centralAct Y (Φ.functor.obj i j y)).map ε) :=
  congrArg (((Φ.functor.fn i j).map x y).map η ≫ ·) ((congrArg (eqToHom _ ≫ ·)
    (Bicategory.whiskerLeft_comp _ _ _)).trans (Category.assoc _ _ _).symm)

/-- The map on 2-morphisms with coefficients of a composite. -/
theorem coefficientMap_comp (Φ : X ⟶ restricted t Y) (Ψ : Y ⟶ Z) {x y : X.toGrayCat.hom i j}
    {f g : x ⟶ y} {a : E} {s : E'} (ε : t.obj a ⟶ s) (η : f ⟶ g ≫ (centralAct X y).obj a) :
    coefficientMap (Y := Z) (Φ ≫ restrictHom t Ψ) ε η =
      ((Ψ.functor.fn i j).map _ _).map (coefficientMap Φ ε η) ≫
        (multipleIso Ψ (((Φ.functor.fn i j).map x y).obj g) s).hom := by
  have h := multipleIso_naturality Ψ (((Φ.functor.fn i j).map x y).obj g) ε
  have h' := (multipleIso_comp Φ (restrictHom t Ψ) g a).trans (congrArg (_ ≫ ·)
    (multipleIso_restrictHom Ψ (((Φ.functor.fn i j).map x y).obj g) a))
  refine (coefficientMap_eq_multipleIso (Φ ≫ restrictHom t Ψ) ε η).trans ?_
  rw [coefficientMap_eq_multipleIso Φ ε η, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) h').trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h.symm)))

/-- The map on 2-morphisms with coefficients of a composite. -/
theorem coefficientMap_comp_left {W : CentralCat.{w, u} k ι E} (Ψ : W ⟶ X)
    (Φ : X ⟶ restricted t Y) {x y : W.toGrayCat.hom i j}
    {f g : x ⟶ y} {a : E} {s : E'} (ε : t.obj a ⟶ s) (η : f ⟶ g ≫ (centralAct W y).obj a) :
    coefficientMap (Y := Y) (Ψ ≫ Φ) ε η = coefficientMap Φ ε
      (((Ψ.functor.fn i j).map x y).map η ≫ (multipleIso Ψ g a).hom) := by
  refine (coefficientMap_eq_multipleIso (Ψ ≫ Φ) ε η).trans ?_
  rw [coefficientMap_eq_multipleIso Φ, CategoryTheory.Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (multipleIso_comp Ψ Φ g a)).trans
    (Category.assoc _ _ _))

/-- **A base change followed by a weak equivalence is a base change.** -/
theorem IsBaseChange.comp {Φ : X ⟶ restricted t Y} (hΦ : IsBaseChange Φ) {Ψ : Y ⟶ Z}
    (hΨ : LinearGrayCat.Functor.IsWeakEquivalence Ψ.functor) :
    IsBaseChange (t := t) (Y := Z) (Φ ≫ restrictHom t Ψ) where
  bijective {i j x y} f g {a s} ε hε := by
    have := hΨ.isEquivalence i j (Φ.functor.obj i j x) (Φ.functor.obj i j y)
    refine (funext (coefficientMap_comp Φ Ψ ε) : _ = _) ▸ ?_
    exact (multipleIso Ψ (((Φ.functor.fn i j).map x y).obj g) s).homToEquiv.bijective.comp
      (((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
        ((Ψ.functor.fn i j).map _ _)).map_bijective _ _).comp (hΦ.bijective f g ε hε))
  exists_retract {i j x y} h := by
    have := hΨ.isEquivalence i j (Φ.functor.obj i j x) (Φ.functor.obj i j y)
    let G := (Ψ.functor.fn i j).map (Φ.functor.obj i j x) (Φ.functor.obj i j y)
    obtain ⟨f, s, ⟨r⟩⟩ := hΦ.exists_retract (G.objPreimage h)
    exact ⟨f, s, ⟨((Retract.ofIso (G.objObjPreimageIso h).symm).trans (r.map G)).trans
      (Retract.ofIso (multipleIso Ψ _ s))⟩⟩
  generates i j := (hΨ.generates i j).trans fun z => (hΦ.generates i j z).map (Ψ.functor.fn i j)

/-- **A weak equivalence followed by a base change is a base change.** -/
theorem IsBaseChange.comp_left {W : CentralCat.{w, u} k ι E} {Φ : X ⟶ restricted t Y}
    (hΦ : IsBaseChange Φ) {Ψ : W ⟶ X}
    (hΨ : LinearGrayCat.Functor.IsWeakEquivalence Ψ.functor) :
    IsBaseChange (t := t) (Y := Y) (Ψ ≫ Φ) where
  bijective {i j x y} f g {a s} ε hε := by
    have := hΨ.isEquivalence i j x y
    refine (funext (coefficientMap_comp_left Ψ Φ ε) : _ = _) ▸ ?_
    exact (hΦ.bijective _ _ ε hε).comp ((multipleIso Ψ g a).homToEquiv.bijective.comp
      ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
        ((Ψ.functor.fn i j).map x y)).map_bijective _ _))
  exists_retract {i j x y} h := by
    have := hΨ.isEquivalence i j x y
    let G := (Ψ.functor.fn i j).map x y
    obtain ⟨f, s, ⟨r⟩⟩ := hΦ.exists_retract h
    exact ⟨G.objPreimage f, s, ⟨r.trans (Retract.ofIso (Bicategory.whiskerRightIso
      (((Φ.functor.fn i j).map _ _).mapIso (G.objObjPreimageIso f).symm) _))⟩⟩
  generates i j := (hΦ.generates i j).trans fun x => (hΨ.generates i j x).map (Φ.functor.fn i j)

end FurtherProofs.MultifusionClassification
