import Canon.HigherFusion.FusionTwo.Classification.Action
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.Lemmas.Bicategory.GrayMonoidAxioms
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.FurtherNotions.GrayMonoidal.GrayData
import Canon.Lemmas.FurtherNotions.GrayMonoidal.StrictHomomorphism
import Canon.Lemmas.ShortProofs.WeakEquivalence.Biessential

/-!
# The monoidal 2-categories of endomorphisms in linear Gray categories

The 2-category of endomorphisms of an object of a linear Gray category is monoidal under the tensor
product, whose comparisons at composites are the interchange cells.  A functor of linear Gray
categories preserves this structure, so it gives a monoidal homomorphism; when it is an equivalence
on the 2-category of endomorphisms, the two monoidal 2-categories are equivalent.

## Main definitions

* `HigherFusion.LinearGrayCat.strictTensor`: the tensor product of endomorphisms.
* `HigherFusion.LinearGrayCat.monoidalBicategory`: the monoidal 2-category of endomorphisms.
* `HigherFusion.LinearGrayCat.Functor.strictTensorHom`: the value of a functor.

## Main results

* `HigherFusion.LinearGrayCat.Functor.areMonoidallyEquivalent`: the monoidal equivalence.
-/

universe w u

open CategoryTheory Bicategory
open DefectTQFT.Pasting ShortProofs.WeakEquivalence
open scoped CategoryTheory.Prod

namespace HigherFusion

variable {k : Type w} [Field k]

/-- Composition with identities of equal 1-morphisms does not change a 2-morphism. -/
theorem sameCell_conj {B : Type*} [Bicategory B] {a b : B} {f f' g g' : a ⟶ b} (h : f = f')
    (c : f' ≅ g') (h' : g' = g) : SameCell (eqToIso h ≪≫ c ≪≫ eqToIso h').hom c.hom :=
  (SameCell.eqToHom_left h _).trans (SameCell.eqToHom_right _ h')

namespace LinearTwoFun

variable {B C : LinearTwoCat.{w, u} k} {g : B → C} (F : LinearTwoFun B C g)

/-- The comparison of a strict 2-functor at an identity is an identity. -/
theorem exists_mapId_eq (x : B) : ∃ e, ((toPseudofunctor F).mapId x).hom = eqToHom e :=
  ⟨F.map_id x, rfl⟩

/-- The comparison of a strict 2-functor at a composite is an identity. -/
theorem exists_mapComp_eq {x y z : B} (p : x ⟶ y) (q : y ⟶ z) :
    ∃ e, ((toPseudofunctor F).mapComp p q).hom = eqToHom e :=
  ⟨F.map_comp p q, rfl⟩

/-- A strict 2-functor preserves whiskerings on the left. -/
theorem sameCell_whiskerLeft {x y z : B} (p : x ⟶ y) {q q' : y ⟶ z} (θ : q ⟶ q') :
    SameCell ((F.map x z).map (p ◁ θ)) ((F.map x y).obj p ◁ (F.map y z).map θ) := by
  rw [F.map_whiskerLeft]
  exact (SameCell.eqToHom_left _ _).trans (SameCell.eqToHom_right _ _)

/-- A strict 2-functor preserves whiskerings on the right. -/
theorem sameCell_whiskerRight {x y z : B} {p p' : x ⟶ y} (η : p ⟶ p') (q : y ⟶ z) :
    SameCell ((F.map x z).map (η ▷ q)) ((F.map x y).map η ▷ (F.map y z).obj q) := by
  rw [F.map_whiskerRight]
  exact (SameCell.eqToHom_left _ _).trans (SameCell.eqToHom_right _ _)

/-- A strict 2-functor that is an equivalence is an equivalence of linear 2-categories. -/
theorem IsEquivalence.isLinearBiequivalence (h : F.IsEquivalence) :
    IsLinearBiequivalence k (toPseudofunctor F) where
  isLinear := ⟨fun a b => (F.linear a b).1, fun a b => (F.linear a b).2⟩
  isEquivalence := Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _ (fun c =>
    let ⟨b, ⟨e⟩⟩ := h.2 c
    ⟨b, e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩) h.1

end LinearTwoFun

namespace LinearGrayCat

variable {ι ι' : Type} (C : LinearGrayCat.{w, u} k ι) (i : ι)

/-- The tensor product of endomorphisms of an object. -/
def strictTensor : StrictTensor (C.hom i i).Obj where
  tensor := C.grayData.comp i i i
  unit := C.unit i
  assoc := C.grayData.assoc_eq i i i i
  unit_tensor := C.grayData.id_comp_eq i i
  tensor_unit := C.grayData.comp_id_eq i i

/-- The monoidal 2-category of endomorphisms of an object. -/
abbrev monoidalBicategory : MonoidalBicategory (C.hom i i).Obj :=
  (C.strictTensor i).monoidalBicategory

/-- The comparison of the tensor product at a composite is an interchange. -/
theorem sameCell_mapComp {x y z : C.hom i i × C.hom i i} (P : x ⟶ y) (Q : y ⟶ z) :
    SameCell ((C.strictTensor i).tensor.mapComp P Q).hom
      (((C.right x.2).map _ _).obj P.1 ◁ (C.interchange Q.1 P.2).hom ▷
        ((C.left z.1).map _ _).obj Q.2) :=
  sameCell_conj _ (whiskerLeftIso (((C.right x.2).map _ _).obj P.1)
    (whiskerRightIso (C.interchange Q.1 P.2) (((C.left z.1).map _ _).obj Q.2))) _

/-- The comparison of the tensor product at an identity is an identity. -/
theorem exists_mapId_eq (x : C.hom i i × C.hom i i) :
    ∃ e, ((C.strictTensor i).tensor.mapId x).hom = eqToHom e := by
  obtain ⟨e, he⟩ := (C.grayData.comp_isCubical i i i).1 x
  exact ⟨e, congrArg Iso.hom he⟩

namespace Functor

variable {C} {D : LinearGrayCat.{w, u} k ι'} {f : ι → ι'} (Φ : Functor C D f) {j l : ι}

/-- A functor preserves products with an object on the right on 1-morphisms. -/
theorem map_right_heq {x y : C.hom i j} (X : x ⟶ y) (b : C.hom j l) :
    HEq (((D.right (Φ.obj j l b)).map _ _).obj (((Φ.fn i j).map x y).obj X))
      (((Φ.fn i l).map _ _).obj (((C.right b).map x y).obj X)) :=
  (obj_heq_of_heq (Φ.obj_tensor x b) (Φ.obj_tensor y b) (Φ.fn_right b x y) X).symm

/-- A functor preserves products with an object on the left on 1-morphisms. -/
theorem map_left_heq (a : C.hom i j) {x y : C.hom j l} (Y : x ⟶ y) :
    HEq (((D.left (Φ.obj i j a)).map _ _).obj (((Φ.fn j l).map x y).obj Y))
      (((Φ.fn i l).map _ _).obj (((C.left a).map x y).obj Y)) :=
  (obj_heq_of_heq (Φ.obj_tensor a x) (Φ.obj_tensor a y) (Φ.fn_left a x y) Y).symm

/-- A functor preserves products with an object on the right on 2-morphisms. -/
theorem map₂_right_heq {x y : C.hom i j} {X X' : x ⟶ y} (η : X ⟶ X') (b : C.hom j l) :
    HEq (((D.right (Φ.obj j l b)).map _ _).map (((Φ.fn i j).map x y).map η))
      (((Φ.fn i l).map _ _).map (((C.right b).map x y).map η)) :=
  (map_heq_of_heq (Φ.obj_tensor x b) (Φ.obj_tensor y b) (Φ.fn_right b x y) η).symm

/-- A functor preserves products with an object on the left on 2-morphisms. -/
theorem map₂_left_heq (a : C.hom i j) {x y : C.hom j l} {Y Y' : x ⟶ y} (θ : Y ⟶ Y') :
    HEq (((D.left (Φ.obj i j a)).map _ _).map (((Φ.fn j l).map x y).map θ))
      (((Φ.fn i l).map _ _).map (((C.left a).map x y).map θ)) :=
  (map_heq_of_heq (Φ.obj_tensor a x) (Φ.obj_tensor a y) (Φ.fn_left a x y) θ).symm

/-- **A functor preserves the tensor product of endomorphisms** with all its structure. -/
theorem map_tensor :
    ((toPseudofunctor (Φ.fn i i)).prod (toPseudofunctor (Φ.fn i i))).comp
        (D.strictTensor (f i)).tensor =
      (C.strictTensor i).tensor.comp (toPseudofunctor (Φ.fn i i)) := by
  refine pseudofunctor_ext (fun x => (Φ.obj_tensor x.1 x.2).symm) (fun {x y} P => ?_)
    (fun {x y P Q} η => ?_) (fun x => ?_) (fun {x y z} P Q => ?_)
  · change HEq (((D.right _).map _ _).obj (((Φ.fn i i).map _ _).obj P.1) ≫
      ((D.left _).map _ _).obj (((Φ.fn i i).map _ _).obj P.2))
      (((Φ.fn i i).map _ _).obj (((C.right x.2).map _ _).obj P.1 ≫ ((C.left y.1).map _ _).obj P.2))
    rw [(Φ.fn i i).map_comp]
    exact comp_heq (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm
      (Φ.map_right_heq i P.1 x.2) (Φ.map_left_heq i y.1 P.2)
  · change HEq (((D.right _).map _ _).map (((Φ.fn i i).map _ _).map η.1) ▷
        ((D.left _).map _ _).obj (((Φ.fn i i).map _ _).obj P.2) ≫
      ((D.right _).map _ _).obj (((Φ.fn i i).map _ _).obj Q.1) ◁
        ((D.left _).map _ _).map (((Φ.fn i i).map _ _).map η.2))
      (((Φ.fn i i).map _ _).map (((C.right x.2).map _ _).map η.1 ▷ ((C.left y.1).map _ _).obj P.2 ≫
        ((C.right x.2).map _ _).obj Q.1 ◁ ((C.left y.1).map _ _).map η.2))
    rw [CategoryTheory.Functor.map_comp, (Φ.fn i i).map_whiskerRight, (Φ.fn i i).map_whiskerLeft]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (_ ▷ _)]
    have h {a a' b b' : C.hom i i} (X : a ⟶ a') (Y : b ⟶ b') :=
      comp_heq (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm
        (Φ.map_right_heq i X b) (Φ.map_left_heq i a' Y)
    refine HEq.trans ?_ (conj_eqToHom_heq _ _ _).symm
    exact vcomp_heq (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm (h _ _) (h _ _) (h _ _)
      (whiskerRight_heq (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm
        (Φ.map_right_heq i ..) (Φ.map_right_heq i ..) (Φ.map₂_right_heq i ..)
        (Φ.map_left_heq i ..))
      (whiskerLeft_heq (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm
        (Φ.map_right_heq i ..) (Φ.map_left_heq i ..) (Φ.map_left_heq i ..)
        (Φ.map₂_left_heq i ..))
  · obtain ⟨e₁, h₁⟩ : ∃ e, ((((toPseudofunctor (Φ.fn i i)).prod (toPseudofunctor (Φ.fn i i))).comp
        (D.strictTensor (f i)).tensor).mapId x).hom = eqToHom e :=
      exists_comp_eqToHom (exists_map₂_eqToHom (D.strictTensor (f i)).tensor
        (exists_prod_eqToHom ((Φ.fn i i).exists_mapId_eq x.1) ((Φ.fn i i).exists_mapId_eq x.2)))
        (D.exists_mapId_eq (f i) _)
    obtain ⟨e₂, h₂⟩ : ∃ e, (((C.strictTensor i).tensor.comp
        (toPseudofunctor (Φ.fn i i))).mapId x).hom = eqToHom e :=
      exists_comp_eqToHom (exists_map₂_eqToHom (toPseudofunctor (Φ.fn i i))
        (C.exists_mapId_eq i x)) ((Φ.fn i i).exists_mapId_eq _)
    rw [h₁, h₂]
    refine eqToHom_heq (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm _ _ ?_
    rw [e₁, e₂]
    exact id_heq (Φ.obj_tensor ..).symm
  · have h₁ : SameCell ((((toPseudofunctor (Φ.fn i i)).prod (toPseudofunctor (Φ.fn i i))).comp
        (D.strictTensor (f i)).tensor).mapComp P Q).hom
        (((D.right _).map _ _).obj (((Φ.fn i i).map _ _).obj P.1) ◁
          (D.interchange (((Φ.fn i i).map _ _).obj Q.1) (((Φ.fn i i).map _ _).obj P.2)).hom ▷
            ((D.left _).map _ _).obj (((Φ.fn i i).map _ _).obj Q.2)) :=
      (SameCell.isId_comp (exists_map₂_eqToHom (D.strictTensor (f i)).tensor
        (exists_prod_eqToHom ((Φ.fn i i).exists_mapComp_eq P.1 Q.1)
          ((Φ.fn i i).exists_mapComp_eq P.2 Q.2)))).trans (D.sameCell_mapComp (f i) _ _)
    have h₂ : SameCell (((C.strictTensor i).tensor.comp
        (toPseudofunctor (Φ.fn i i))).mapComp P Q).hom
        (((Φ.fn i i).map _ _).obj (((C.right x.2).map _ _).obj P.1) ◁
          ((Φ.fn i i).map _ _).map (C.interchange Q.1 P.2).hom ▷
            ((Φ.fn i i).map _ _).obj (((C.left z.1).map _ _).obj Q.2)) :=
      (SameCell.comp_isId ((Φ.fn i i).exists_mapComp_eq _ _)).trans
        (((C.sameCell_mapComp i P Q).map₂ (toPseudofunctor (Φ.fn i i))).trans
          (((Φ.fn i i).sameCell_whiskerLeft _ _).trans
            (SameCell.whiskerLeft rfl ((Φ.fn i i).sameCell_whiskerRight _ _))))
    refine h₁.heq.trans (HEq.trans ?_ h₂.heq.symm)
    have hl := (comp_heq (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm
      (Φ.map_right_heq i Q.1 x.2) (Φ.map_left_heq i z.1 P.2)).trans
        (heq_of_eq ((Φ.fn i i).map_comp _ _).symm)
    have hr := (comp_heq (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm
      (Φ.map_left_heq i y.1 P.2) (Φ.map_right_heq i Q.1 y.2)).trans
        (heq_of_eq ((Φ.fn i i).map_comp _ _).symm)
    have hs := Φ.map_left_heq i z.1 Q.2
    exact whiskerLeft_heq (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm
      (Φ.map_right_heq i P.1 x.2)
      (comp_heq (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm hl hs)
      (comp_heq (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm hr hs)
      (whiskerRight_heq (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm (Φ.obj_tensor ..).symm hl hr
        (Φ.fn_interchange Q.1 P.2).symm hs)

/-- A functor on the 2-category of endomorphisms of an object, as a pseudofunctor that preserves the
tensor product. -/
def strictTensorHom : StrictTensorHom (C.strictTensor i) (D.strictTensor (f i)) where
  toPseudofunctor := toPseudofunctor (Φ.fn i i)
  map_tensor := Φ.map_tensor i
  map_unit := (Φ.obj_unit i).symm
  mapId_unit := ⟨(Φ.fn i i).map_id _, rfl⟩

/-- **Functors of linear Gray categories give monoidal equivalences**: when a functor is an
equivalence on the 2-category of endomorphisms of an object, this is monoidally equivalent to the
2-category of endomorphisms of the value. -/
theorem areMonoidallyEquivalent (h : (Φ.fn i i).IsEquivalence) :
    AreMonoidallyEquivalent k (C.monoidalBicategory i) (D.monoidalBicategory (f i)) :=
  ⟨(Φ.strictTensorHom i).monoidalHomomorphism, h.isLinearBiequivalence⟩

end Functor

end LinearGrayCat

end HigherFusion
