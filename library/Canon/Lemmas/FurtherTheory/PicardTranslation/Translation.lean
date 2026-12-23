import Canon.ClassicalLanglands.Picard.TensorMap
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.FurtherTheory.PicardTranslation.LineBundleTwist

/-!
# Translations of the Picard stack

Tensoring with a line bundle on a scheme is an equivalence on the points of its Picard stack over
each algebra, so its pullback is an equivalence of crystals.

## Main definitions and results

* `FurtherTheory.picardTranslation X c`: the translation by a line bundle.
* `FurtherTheory.isEquivalence_picardTranslation`: over each algebra it is an equivalence.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry ClassicalLanglands
open AlgebraicGeometry.LineBundleTensor
open Scheme.Modules (tensorMap tensorPullback)
open scoped CategoryTheory.Bicategory

namespace FurtherTheory.InvertibleFactor

section Fibre

variable {k : Type u} [CommRing k] {A B : ClassicalPrestack k}
  (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)

/-- A fully faithful morphism of prestacks in groupoids that reaches every point of the second over
its algebra is an equivalence on the points over each algebra. -/
theorem isEquivalence_inducedFunctor [F.toFunctor.Full] [F.toFunctor.Faithful]
    (h : ∀ b : B.obj, ∃ (a : A.obj) (i : F.obj a ≅ b), B.p.IsHomLift (𝟙 (B.p.obj b)) i.hom)
    (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor
      (ClassicalPrestack.fiberInclusion_comp_eq F R)).IsEquivalence where
  faithful := ⟨fun {x y} φ ψ e => Subtype.ext (F.toFunctor.map_injective (congrArg Subtype.val e))⟩
  full := ⟨fun {x y} ψ => by
    obtain ⟨φ, hφ⟩ := F.toFunctor.map_surjective ψ.1
    have := ψ.2
    have hl : A.p.IsHomLift (𝟙 R) φ := (F.isHomLift_iff _ _).1 (hφ ▸ ψ.2)
    exact ⟨⟨φ, hl⟩, Subtype.ext hφ⟩⟩
  essSurj := ⟨fun ⟨b, hb⟩ => by
    subst hb
    obtain ⟨a, i, hi⟩ := h b
    have ha : A.p.obj a = B.p.obj b := by
      rw [← F.w_obj a]
      exact IsHomLift.domain_eq B.p (𝟙 (B.p.obj b)) i.hom
    have := IsHomLift.lift_id_inv B.p (B.p.obj b) i
    exact ⟨⟨a, ha⟩, ⟨⟨⟨i.hom, hi⟩, ⟨i.inv, this⟩, Subtype.ext i.hom_inv_id,
      Subtype.ext i.inv_hom_id⟩⟩⟩⟩

end Fibre

end FurtherTheory.InvertibleFactor

namespace FurtherTheory.PairProduct

variable {k : Type u} [CommRing k] {Φ : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}}
  {hΦ : ∀ R, IsGroupoid (Φ.obj R)}
  {t : ∀ {R : CommAlgCat.{u} k}, Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩}
  {th : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩},
    ((Φ.map f.toLoc).toFunctor.obj x ⟶ x') → ((Φ.map f.toLoc).toFunctor.obj y ⟶ y') →
      ((Φ.map f.toLoc).toFunctor.obj (t x y) ⟶ t x' y')}
  (hth : ∀ {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) {x y : Φ.obj ⟨R⟩}
    {x' y' : Φ.obj ⟨S⟩} {x'' y'' : Φ.obj ⟨T⟩} (u : (Φ.map f.toLoc).toFunctor.obj x ⟶ x')
    (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y') (u' : (Φ.map g.toLoc).toFunctor.obj x' ⟶ x'')
    (v' : (Φ.map g.toLoc).toFunctor.obj y' ⟶ y''),
    th (f ≫ g)
        ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x ≫
          (Φ.map g.toLoc).toFunctor.map u ≫ u')
        ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app y ≫
          (Φ.map g.toLoc).toFunctor.map v ≫ v') =
      (Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (t x y) ≫
        (Φ.map g.toLoc).toFunctor.map (th f u v) ≫ th g u' v')
  (c : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofPseudofunctor Φ hΦ).toBasedCategory)

/-- The pair of a point and the member of a family over all algebras. -/
abbrev withFamily : (ClassicalPrestack.ofPseudofunctor Φ hΦ).toBasedCategory ⥤ᵇ
    ((ClassicalPrestack.ofPseudofunctor Φ hΦ).prod
      (ClassicalPrestack.ofPseudofunctor Φ hΦ)).toBasedCategory :=
  ClassicalPrestack.prodLift (BasedFunctor.id _)
    ((ClassicalPrestack.toFinal (ClassicalPrestack.ofPseudofunctor Φ hΦ)).comp c)

/-- The product with the members of a family over all algebras. -/
abbrev translate : (ClassicalPrestack.ofPseudofunctor Φ hΦ).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofPseudofunctor Φ hΦ).toBasedCategory :=
  (withFamily c).comp (productMap hΦ hth)

/-- The pair of a point and the member of the family over its algebra. -/
abbrev pairAt (a : Pseudofunctor.Grothendieck Φ) : Pair hΦ :=
  (withFamily c).obj a

/-- The member of the family over a map of algebras. -/
abbrev memberMap {a a' : Pseudofunctor.Grothendieck Φ} (f : a.base ⟶ a'.base) :
    right (pairAt c a) ⟶ right (pairAt c a') :=
  c.map (X := a.base) (Y := a'.base) f

/-- The morphism of moved members over a map of algebras. -/
def movedMember {a a' : Pseudofunctor.Grothendieck Φ} (f : a.base ⟶ a'.base) :
    moved (pairAt c a) ⟶ moved (pairAt c a') :=
  inv (toMoved (pairAt c a)) ≫ memberMap c f ≫ toMoved (pairAt c a')

theorem movedMember_base {a a' : Pseudofunctor.Grothendieck Φ} (f : a.base ⟶ a'.base) :
    (movedMember c f).base = f := by
  have h₂ : (memberMap c f).base =
      eqToHom (base_eq (pairAt c a)) ≫ f ≫ eqToHom (base_eq (pairAt c a')).symm :=
    Functor.congr_hom c.w f
  refine (cancel_epi (eqToHom (base_eq (pairAt c a)))).1 ?_
  refine (congrArg Pseudofunctor.Grothendieck.Hom.base
    (IsIso.hom_inv_id_assoc (toMoved (pairAt c a))
      (memberMap c f ≫ toMoved (pairAt c a')))).trans ?_
  change (memberMap c f).base ≫ eqToHom (base_eq (pairAt c a')) = eqToHom (base_eq (pairAt c a)) ≫ f
  rw [h₂]
  refine (Category.assoc _ _ _).trans (congrArg (eqToHom (base_eq (pairAt c a)) ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (eqToHom_trans _ _)).trans
    (Category.comp_id f))

/-- The morphism of moved members over a map of algebras, in the fibre. -/
def memberFiber {a a' : Pseudofunctor.Grothendieck Φ} (f : a.base ⟶ a'.base) :
    (Φ.map f.toLoc).toFunctor.obj (moved (pairAt c a)).fiber ⟶ (moved (pairAt c a')).fiber :=
  eqToHom (by rw [movedMember_base]; rfl) ≫ (movedMember c f).fiber

/-- The translation is the product with the moved members. -/
theorem translate_map {a a' : Pseudofunctor.Grothendieck Φ} (f : a.base ⟶ a'.base)
    (u : (Φ.map f.toLoc).toFunctor.obj a.fiber ⟶ a'.fiber) :
    (translate hth c).map (⟨f, u⟩ : a ⟶ a') =
      (⟨f, th f u (memberFiber c f)⟩ : Pseudofunctor.Grothendieck.Hom
        (⟨a.base, t a.fiber (moved (pairAt c a)).fiber⟩ : Pseudofunctor.Grothendieck Φ)
        ⟨a'.base, t a'.fiber (moved (pairAt c a')).fiber⟩) :=
  rfl

variable (hb : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩}
  (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y'),
  Function.Bijective fun u : (Φ.map f.toLoc).toFunctor.obj x ⟶ x' => th f u v)
include hb

/-- If multiplication with a morphism over a map of algebras is bijective, the translation is fully
faithful. -/
theorem bijective_translate_map (a a' : Pseudofunctor.Grothendieck Φ) :
    Function.Bijective fun φ : a ⟶ a' => (translate hth c).map φ := by
  refine ⟨fun φ φ' h => ?_, fun ψ => ?_⟩
  · obtain ⟨f, u⟩ := φ
    obtain ⟨f', u'⟩ := φ'
    obtain rfl : f = f' := congrArg Pseudofunctor.Grothendieck.Hom.base h
    have h' := (translate_map hth c f u).symm.trans (h.trans (translate_map hth c f u'))
    injection h' with _ h'
    exact congrArg (Pseudofunctor.Grothendieck.Hom.mk f) ((hb f (memberFiber c f)).1 h')
  · obtain ⟨f, w⟩ := ψ
    obtain ⟨u, hu⟩ := (hb (S := a'.base) f (memberFiber c f)).2 w
    exact ⟨⟨f, u⟩, congrArg (Pseudofunctor.Grothendieck.Hom.mk f) hu⟩

omit hb in
/-- If every point over an algebra is a product with any other, the translation reaches every point
over its algebra. -/
theorem exists_translate_iso
    (hs : ∀ {R : CommAlgCat.{u} k} (x y : Φ.obj ⟨R⟩), ∃ z : Φ.obj ⟨R⟩, Nonempty (t z y ⟶ x))
    (b : Pseudofunctor.Grothendieck Φ) :
    ∃ (a : Pseudofunctor.Grothendieck Φ) (i : (translate hth c).obj a ≅ b),
      (ClassicalPrestack.ofPseudofunctor Φ hΦ).p.IsHomLift (𝟙 b.base) i.hom := by
  obtain ⟨R, x⟩ := b
  obtain ⟨z, ⟨e⟩⟩ := hs x (moved (pairAt c (⟨R, x⟩ : Pseudofunctor.Grothendieck Φ))).fiber
  let ψ : (⟨R, t z (moved (pairAt c (⟨R, x⟩ : Pseudofunctor.Grothendieck Φ))).fiber⟩ :
      Pseudofunctor.Grothendieck Φ) ⟶ ⟨R, x⟩ :=
    { base := 𝟙 R, fiber := (Φ.mapId ⟨R⟩).hom.toNatTrans.app _ ≫ e }
  have := isIso_of_isIso_base ψ hΦ (inferInstanceAs (IsIso (𝟙 R)))
  exact ⟨⟨R, z⟩, @asIso _ _ _ _ ψ this, IsHomLift.map (Pseudofunctor.Grothendieck.forget Φ) ψ⟩

end FurtherTheory.PairProduct

namespace FurtherTheory.InvertibleFactor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
  {F : C ⥤ Scheme.{u}} {H : D ⥤ Cᵒᵖ}

/-- **Multiplication with a fixed morphism of line bundles is bijective** on morphisms of line
bundles over a map. -/
theorem bijective_tensorFiberHom {R S : D} (f : R ⟶ S) {x y : (points F H).obj ⟨R⟩}
    {x' y' : (points F H).obj ⟨S⟩} (v : ((points F H).map f.toLoc).toFunctor.obj y ⟶ y') :
    Function.Bijective fun u : ((points F H).map f.toLoc).toFunctor.obj x ⟶ x' =>
      tensorFiberHom f u v := by
  have := (Scheme.Modules.IsInvertible.isVectorBundle x.of.property).isIso_tensorPullback
    (baseMap f) (Scheme.Modules.IsInvertible.isVectorBundle y.of.property)
  let p := tensorPullback (baseMap f) x.of.obj y.of.obj
  let vi := (ObjectProperty.ι _).mapIso v.iso
  have key : ∀ u : ((points F H).map f.toLoc).toFunctor.obj x ⟶ x',
      moduleHom (tensorFiberHom f u v) = p ≫ tensorMap (moduleHom u) vi.hom := fun u =>
    moduleHom_tensorFiberHom f u v
  have hext : ∀ {z z' : (points F H).obj ⟨S⟩} (u u' : z ⟶ z'),
      moduleHom u = moduleHom u' → u = u' := fun u u' h => Core.hom_ext (ObjectProperty.hom_ext _ h)
  refine ⟨fun u u' h => hext _ _ ?_, fun w => ?_⟩
  · have h' := (cancel_epi p).1 ((key u).symm.trans ((congrArg moduleHom h).trans (key u')))
    exact (existsUnique_tensorMap (x := (((points F H).map f.toLoc).toFunctor.obj x).of)
      (x' := x'.of) (n := (((points F H).map f.toLoc).toFunctor.obj y).of) (n' := y'.of) vi
      _).unique h' rfl
  · obtain ⟨u, hu, -⟩ := existsUnique_tensorMap
      (x := (((points F H).map f.toLoc).toFunctor.obj x).of)
      (x' := x'.of) (n := (((points F H).map f.toLoc).toFunctor.obj y).of) (n' := y'.of) vi
      (inv p ≫ moduleHom w)
    have hw : IsIso (moduleHom w) := ((ObjectProperty.ι _).mapIso w.iso).isIso_hom
    have := isIso_of_isIso_tensorMap
      (x := (((points F H).map f.toLoc).toFunctor.obj x).of) (x' := x'.of)
      (n := (((points F H).map f.toLoc).toFunctor.obj y).of) (n' := y'.of) vi u
      (hu ▸ inferInstance)
    refine ⟨⟨ObjectProperty.isoMk _ (asIso u)⟩, hext _ _ ((key _).trans ?_)⟩
    exact (congrArg (p ≫ ·) hu).trans (IsIso.hom_inv_id_assoc p _)

variable {k : Type u} [CommRing k] {H : CommAlgCat.{u} k ⥤ Cᵒᵖ}
  (hΦ : ∀ R, IsGroupoid ((points F H).obj R))
  (c : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofPseudofunctor (points F H) hΦ).toBasedCategory)

/-- The tensor product with a family of line bundles over all algebras. -/
abbrev twistPoints : (ClassicalPrestack.ofPseudofunctor (points F H) hΦ).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofPseudofunctor (points F H) hΦ).toBasedCategory :=
  (ClassicalPrestack.prodLift (BasedFunctor.id _)
    ((ClassicalPrestack.toFinal (ClassicalPrestack.ofPseudofunctor (points F H) hΦ)).comp c)).comp
      (tensorOfPairs F H hΦ)

theorem isEquivalence_twistPoints (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor
      (ClassicalPrestack.fiberInclusion_comp_eq (twistPoints hΦ c) R)).IsEquivalence := by
  have hb := PairProduct.bijective_translate_map (hΦ := hΦ)
    (th := fun {_ _} f {_ _ _ _} => tensorFiberHom f)
    tensorFiberHom_comp c fun f _ _ _ _ v => bijective_tensorFiberHom f v
  have : (twistPoints hΦ c).toFunctor.Full := ⟨fun {a a'} => (hb a a').2⟩
  have : (twistPoints hΦ c).toFunctor.Faithful := ⟨fun {a a'} => (hb a a').1⟩
  refine isEquivalence_inducedFunctor (twistPoints hΦ c) (fun b => ?_) R
  refine PairProduct.exists_translate_iso (hΦ := hΦ)
    (th := fun {_ _} f {_ _ _ _} => tensorFiberHom f) tensorFiberHom_comp c (fun x y => ?_) b
  have := isEquivalence_twist y.of
  exact ⟨⟨(twist y.of).objPreimage x.of⟩, ⟨⟨(twist y.of).objObjPreimageIso x.of⟩⟩⟩

end FurtherTheory.InvertibleFactor

namespace FurtherTheory

/-- The pairs of a line bundle and the member of a family over its algebra. -/
def pairWith {k : CommRingCat.{u}} (X : Over (Spec k))
    (c : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    (picardPrestack X).toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory :=
  ClassicalPrestack.prodLift (BasedFunctor.id _)
    ((ClassicalPrestack.toFinal (picardPrestack X)).comp c)

/-- The translation of the Picard stack of `X` by a line bundle `c` on `X`, given by its inverse
images over all algebras: the morphism `M ↦ M ⊗ c`. -/
def picardTranslation {k : CommRingCat.{u}} (X : Over (Spec k))
    (c : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    (picardPrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
  (pairWith X c).comp (picardTensor X)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **A translation of the Picard stack is an equivalence** on the points over each algebra. -/
theorem isEquivalence_picardTranslation {k : CommRingCat.{u}} (X : Over (Spec k))
    (c : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor
      (ClassicalPrestack.fiberInclusion_comp_eq (picardTranslation X c) R)).IsEquivalence :=
  InvertibleFactor.isEquivalence_twistPoints (fun R => isGroupoid_picardPoints X R) c R

end FurtherTheory

end
