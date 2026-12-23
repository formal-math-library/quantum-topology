/-
Base changes of linear Gray categories along fully faithful functors and equivalences.
-/
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Cone

/-!
# Base changes along equivalences

A base change of linear Gray categories along a fully faithful functor is fully faithful on
2-morphisms, as identities are universal arrows.  Along an equivalence every 1-morphism between
values is a retract of a value.

* `FurtherProofs.MultifusionClassification.IsBaseChange.map_bijective`
* `FurtherProofs.MultifusionClassification.IsBaseChange.exists_retract_value`
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

/-- Identities are universal arrows from a fully faithful functor. -/
theorem isUniversalArrow_id {E : Type u₁} [Category.{v₁} E] {E' : Type u₂} [Category.{v₂} E']
    (t : E ⥤ E') [t.Full] [t.Faithful] (a : E) : IsUniversalArrow t (𝟙 (t.obj a)) := fun e => by
  simpa only [Category.comp_id] using
    (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful t).map_bijective e a

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {E' : Type u₂} [Category.{v₂} E']
  [Preadditive E'] [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E'}
  [t.Braided] [t.Additive] [t.Linear k] {X : CentralCat.{w, u} k ι E} {Y : CentralCat.{w, u} k ι E'}

/-- The unit of `E` acts trivially on the endomorphisms of an object. -/
def centralActUnit (X : CentralCat.{w, u} k ι E) {i j : ι} (x : X.toGrayCat.hom i j) :
    𝟙 x ≅ (centralAct X x).obj (𝟙_ E) :=
  Functor.Monoidal.εIso (X.central.fn i ⋙ X.toGrayCat.actRight x)

/-- A functor over `t` carries the action of an object to that of its value. -/
def valueActIso (Φ : X ⟶ restricted t Y) {i j : ι} (x : X.toGrayCat.hom i j) (a : E) :
    ((Φ.functor.fn i j).map x x).obj ((centralAct X x).obj a) ≅
      (centralAct Y (Φ.functor.obj i j x)).obj (t.obj a) :=
  (centralActIso Φ x).app a

/-- The map on 2-morphisms with coefficients. -/
theorem coefficientMap_eq (Φ : X ⟶ restricted t Y) {i j : ι} {x y : X.toGrayCat.hom i j}
    {f g : x ⟶ y} {a : E} {s : E'} (ε : t.obj a ⟶ s) (η : f ⟶ g ≫ (centralAct X y).obj a) :
    coefficientMap Φ ε η = ((Φ.functor.fn i j).map x y).map η ≫
      eqToHom ((Φ.functor.fn i j).map_comp _ _) ≫
      Bicategory.whiskerLeft (((Φ.functor.fn i j).map x y).obj g) ((valueActIso Φ y a).hom ≫
        (centralAct Y (Φ.functor.obj i j y)).map ε) :=
  rfl

/-- A base change along a fully faithful functor is bijective on 2-morphisms. -/
theorem IsBaseChange.map_bijective [t.Full] [t.Faithful] {Φ : X ⟶ restricted t Y}
    (hΦ : IsBaseChange Φ) {i j : ι} {x y : X.toGrayCat.hom i j} (f g : x ⟶ y) :
    Function.Bijective fun η : f ⟶ g => ((Φ.functor.fn i j).map x y).map η := by
  let u : g ≅ g ≫ (centralAct X y).obj (𝟙_ E) :=
    (Bicategory.rightUnitor g).symm ≪≫ Bicategory.whiskerLeftIso g (centralActUnit X y)
  let V := ((Φ.functor.fn i j).map x y).mapIso u ≪≫ eqToIso ((Φ.functor.fn i j).map_comp _ _) ≪≫
    Bicategory.whiskerLeftIso (((Φ.functor.fn i j).map x y).obj g) (valueActIso Φ y (𝟙_ E))
  have h (η : f ⟶ g) : coefficientMap Φ (𝟙 (t.obj (𝟙_ E))) (η ≫ u.hom) ≫ V.inv =
      ((Φ.functor.fn i j).map x y).map η := by
    rw [Iso.comp_inv_eq, coefficientMap_eq, CategoryTheory.Functor.map_id, Category.comp_id,
      CategoryTheory.Functor.map_comp, Category.assoc]
    rfl
  have h' := hΦ.bijective f g (𝟙 (t.obj (𝟙_ E))) (isUniversalArrow_id t _)
  refine (funext h : _ = _) ▸ ?_
  exact V.symm.homToEquiv.bijective.comp (h'.comp u.homToEquiv.bijective)

/-- The 1-morphisms between values of a base change along an essentially surjective functor are
retracts of values. -/
theorem IsBaseChange.exists_retract_value [t.EssSurj] {Φ : X ⟶ restricted t Y}
    (hΦ : IsBaseChange Φ) {i j : ι} {x y : X.toGrayCat.hom i j}
    (h : Φ.functor.obj i j x ⟶ Φ.functor.obj i j y) :
    ∃ f : x ⟶ y, Nonempty (Retract h (((Φ.functor.fn i j).map x y).obj f)) := by
  obtain ⟨f, s, ⟨r⟩⟩ := hΦ.exists_retract h
  exact ⟨f ≫ (centralAct X y).obj (t.objPreimage s), ⟨r.trans (Retract.ofIso
    (eqToIso ((Φ.functor.fn i j).map_comp _ _) ≪≫ Bicategory.whiskerLeftIso _
      (valueActIso Φ y (t.objPreimage s) ≪≫ (centralAct Y (Φ.functor.obj i j y)).mapIso
        (t.objObjPreimageIso s))).symm)⟩⟩

end FurtherProofs.MultifusionClassification
