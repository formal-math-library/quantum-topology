/-
Base changes of linear Gray categories, and families of them over the spectrum.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Restrict
import Canon.Lemmas.FurtherProofs.MultifusionClassification.EquivariantFunctor
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Families
import Mathlib.CategoryTheory.Category.ULift

/-!
# Cones of base changes

Let `C` be a linear Gray category over `E` and `D` one over `E'`.  A strict functor `C ⟶ D` over a
braided functor `t : E ⥤ E'` is a base change if the 2-morphisms of `D` between values are the
2-morphisms of `C` with coefficients in the right adjoint of `t`, and the values generate the
1-morphisms and the objects of `D`.

A cone consists of a multifusion 2-category with centre `E`, a family of multifusion 2-categories
with centre `sVect` over a model of the spectrum of `E`, and base changes of the one to the members
of the other.

## Main definitions

* `FurtherProofs.MultifusionClassification.IsBaseChange`: base changes.
* `FurtherProofs.MultifusionClassification.BaseChangeCone`: the category of cones, with its
  functors to the sources and to the families.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

section

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

/-- The action of `E` on the endomorphisms of an object of a linear Gray category over `E`. -/
def centralAct (X : CentralCat.{w, u} k ι E) {i j : ι} (x : X.toGrayCat.hom i j) : E ⥤ (x ⟶ x) :=
  X.central.fn i ⋙ X.toGrayCat.actRight x

/-- A morphism commutes with the actions of `E`. -/
def centralActIso {X Y : CentralCat.{w, u} k ι E} (Φ : X ⟶ Y) {i j : ι}
    (x : X.toGrayCat.hom i j) :
    centralAct X x ⋙ (Φ.functor.fn i j).map x x ≅ centralAct Y (Φ.functor.obj i j x) :=
  eqToIso (congrArg (X.central.fn i ⋙ ·) (Φ.functor.actRight_comp_fn x)) ≪≫
    Functor.isoWhiskerRight (Φ.compat.iso i) (Y.toGrayCat.actRight (Φ.functor.obj i j x))

variable {E' : Type u₂} [Category.{v₂} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] (t : E ⥤ E') [t.Braided] [t.Additive] [t.Linear k]

/-- A universal arrow from a functor to an object. -/
def IsUniversalArrow {a : E} {s : E'} (ε : t.obj a ⟶ s) : Prop :=
  ∀ e : E, Function.Bijective fun h : e ⟶ a => t.map h ≫ ε

variable {t}

/-- The map on 2-morphisms with coefficients. -/
def coefficientMap {X : CentralCat.{w, u} k ι E} {Y : CentralCat.{w, u} k ι E'}
    (Φ : X ⟶ restricted t Y) {i j : ι} {x y : X.toGrayCat.hom i j} {f g : x ⟶ y} {a : E}
    {s : E'} (ε : t.obj a ⟶ s) (η : f ⟶ g ≫ (centralAct X y).obj a) :
    ((Φ.functor.fn i j).map x y).obj f ⟶
      ((Φ.functor.fn i j).map x y).obj g ≫ (centralAct Y (Φ.functor.obj i j y)).obj s :=
  ((Φ.functor.fn i j).map x y).map η ≫ eqToHom ((Φ.functor.fn i j).map_comp _ _) ≫
    Bicategory.whiskerLeft (((Φ.functor.fn i j).map x y).obj g)
      ((centralActIso Φ y).hom.app a ≫ (centralAct Y (Φ.functor.obj i j y)).map ε)

/-- A strict functor over `t : E ⥤ E'` is a *base change* along `t`. -/
structure IsBaseChange {X : CentralCat.{w, u} k ι E} {Y : CentralCat.{w, u} k ι E'}
    (Φ : X ⟶ restricted t Y) : Prop where
  /-- The 2-morphisms are those with coefficients in the right adjoint of `t`. -/
  bijective {i j : ι} {x y : X.toGrayCat.hom i j} (f g : x ⟶ y) {a : E} {s : E'}
    (ε : t.obj a ⟶ s) (hε : IsUniversalArrow t ε) :
    Function.Bijective (coefficientMap Φ (f := f) (g := g) ε)
  /-- The 1-morphisms between values are retracts of multiples of values. -/
  exists_retract {i j : ι} {x y : X.toGrayCat.hom i j}
    (h : Φ.functor.obj i j x ⟶ Φ.functor.obj i j y) : ∃ (f : x ⟶ y) (s : E'),
      Nonempty (Retract h (((Φ.functor.fn i j).map x y).obj f ≫
        (centralAct Y (Φ.functor.obj i j y)).obj s))
  /-- The values generate. -/
  generates (i j : ι) : (Y.toGrayCat.hom i j).Generates (Φ.functor.obj i j)

end

/-! ### Cones -/

section

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E]

/-- A family of linear Gray monoids over `sVect`, indexed by a model of the spectrum of `E`, is a
family of linear Gray monoids over `E`. -/
def restrictFamily (P : FreeModel k E) (D : P.Obj ⥤ SuperMultifusion k) :
    P.Obj ⥤ CentralCat.{u, u} k (Fin 1) E where
  obj p := restricted (P.fiber.obj p).functor (D.obj p).toCentralCat
  map {p q} f := (restrictOver (P.fiber.obj p).functor).map (D.map f).1 ≫
    (restrictAlong.map (P.fiber.map f)).app (D.obj q).toCentralCat
  map_id p := by
    rw [D.map_id, P.fiber.map_id, restrictAlong.map_id]
    exact (Category.comp_id _).trans ((restrictOver (P.fiber.obj p).functor).map_id _)
  map_comp {p q r} f g := by
    rw [D.map_comp, P.fiber.map_comp, restrictAlong.map_comp]
    refine (congrArg (· ≫ _) ((restrictOver (P.fiber.obj p).functor).map_comp
      (D.map f).1 (D.map g).1)).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg ((restrictOver (P.fiber.obj p).functor).map (D.map f).1 ≫ ·)
      ((restrictAlong.map (P.fiber.map f)).naturality_assoc (D.map g).1 _)

/-- A multifusion 2-category with centre `E`, a family of multifusion 2-categories with centre
`sVect` over a model of the spectrum of `E`, and base changes of the one to the members of the
other. -/
structure BaseChangeCone (P : FreeModel k E) where
  /-- The multifusion 2-category with centre `E`. -/
  source : Centred k E
  /-- The family. -/
  target : P.Obj ⥤ SuperMultifusion k
  /-- The family is equivariant. -/
  map_parity (p : P.Obj) : target.map (P.parity.app p) =
    SuperMultifusion.parityAction.app (target.obj p)
  /-- The base changes. -/
  leg (p : P.Obj) : source.toCentralCat ⟶ (restrictFamily P target).obj p
  /-- They are natural. -/
  leg_map {p q : P.Obj} (f : p ⟶ q) : leg p ≫ (restrictFamily P target).map f = leg q
  /-- They are base changes. -/
  isBaseChange (p : P.Obj) : IsBaseChange (t := (P.fiber.obj p).functor)
    (Y := (target.obj p).toCentralCat) (leg p)

namespace BaseChangeCone

variable {P : FreeModel k E}

/-- The morphisms are weak equivalences of the sources and of the families. -/
@[ext]
structure Hom (X Y : BaseChangeCone P) where
  /-- The weak equivalence of the sources. -/
  source : X.source ⟶ Y.source
  /-- The weak equivalences of the families. -/
  target : X.target ⟶ Y.target
  /-- They commute with the base changes. -/
  leg_comp (p : P.Obj) : X.leg p ≫ (restrictOver (P.fiber.obj p).functor).map (target.app p).1 =
    source.1 ≫ Y.leg p

instance : Category (BaseChangeCone P) where
  Hom := Hom
  id X := ⟨𝟙 X.source, 𝟙 X.target, fun p =>
    ((congrArg (X.leg p ≫ ·) ((restrictOver (P.fiber.obj p).functor).map_id _)).trans
      (Category.comp_id (X.leg p))).trans (Category.id_comp (X.leg p)).symm⟩
  comp f g := ⟨f.source ≫ g.source, f.target ≫ g.target, fun p =>
    (congrArg (_ ≫ ·) ((restrictOver (P.fiber.obj p).functor).map_comp (f.target.app p).1
      (g.target.app p).1)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (f.leg_comp p)).trans ((Category.assoc _ _ _).trans
          ((congrArg (f.source.1 ≫ ·) (g.leg_comp p)).trans (Category.assoc _ _ _).symm))))⟩
  id_comp f := Hom.ext (Category.id_comp f.source) (Category.id_comp f.target)
  comp_id f := Hom.ext (Category.comp_id f.source) (Category.comp_id f.target)
  assoc f g h := Hom.ext (Category.assoc f.source g.source h.source)
    (Category.assoc f.target g.target h.target)

variable (P)

/-- The sources of the cones. -/
def sourceFunctor : BaseChangeCone P ⥤ Centred k E where
  obj X := X.source
  map f := f.source

/-- The families of the cones. -/
def targetFunctor : BaseChangeCone P ⥤
    AsSmall.{u + 1} (EquivariantFunctor P.parity (SuperMultifusion.parityAction (k := k))) where
  obj X := ⟨⟨X.target, X.map_parity⟩⟩
  map f := ⟨ObjectProperty.homMk f.target⟩

end BaseChangeCone

end

end FurtherProofs.MultifusionClassification
