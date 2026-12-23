/-
The category of relations between linear Gray categories with central functors.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Projections
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Strict

/-!
# Morphisms of relations

A morphism of relations is a morphism on each side that carries pairs to pairs.

## Main definitions

* `Related.Hom A B`: the morphisms, with the category of relations.
* `Related.leftFunctor`, `Related.rightFunctor`: the two sides, as functors.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells GrayRelation
open LinearTwoCat (castEnd)

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {i j : ι}

namespace PairPredicates

variable {X Y : LinearGrayCat.{w, u} k ι} (P : PairPredicates X Y) {x x' : X.hom i j}
  {y y' : Y.hom i j} (hx : x = x') (hy : y = y')

/-- Pairs of endomorphisms do not depend on the names of their objects. -/
theorem one_castEnd {f : x ⟶ x} {g : y ⟶ y} (h : P.one f g) :
    P.one ((castEnd hx).obj f) ((castEnd hy).obj g) := by
  subst hx hy; exact h

/-- Pairs of 2-morphisms of endomorphisms do not depend on the names of their objects. -/
theorem two_castEnd {f f' : x ⟶ x} {g g' : y ⟶ y} {θ : f ⟶ f'} {κ : g ⟶ g'} (h : P.two θ κ) :
    P.two ((castEnd hx).map θ) ((castEnd hy).map κ) := by
  subst hx hy; exact h

/-- Pairs of 2-morphisms do not depend on the names of their sources. -/
theorem two_eqToHom {f f₁ f' : x ⟶ x'} {g g₁ g' : y ⟶ y'} (hf : f = f₁) (hg : g = g₁) {θ : f₁ ⟶ f'}
    {κ : g₁ ⟶ g'} (h : P.two θ κ) : P.two (eqToHom hf ≫ θ) (eqToHom hg ≫ κ) := by
  subst hf hg
  simpa using h

end PairPredicates

namespace Related

/-- Morphisms that respect the relations. -/
@[ext]
structure Hom (A B : Related.{w, u} k ι E) where
  /-- The morphism of the first sides. -/
  left : A.left ⟶ B.left
  /-- The morphism of the second sides. -/
  right : A.right ⟶ B.right
  /-- Pairs of objects are carried to pairs of objects. -/
  obj {i j : ι} (a : A.rel.P.Obj i j) :
    B.rel.obj (left.functor.obj i j a.fst) (right.functor.obj i j a.snd)
  /-- Pairs of 1-morphisms are carried to pairs of 1-morphisms. -/
  one {i j : ι} {a b : A.rel.P.Obj i j} (f : PairPredicates.Hom a b) :
    B.rel.one (((left.functor.fn i j).map _ _).obj f.fst)
      (((right.functor.fn i j).map _ _).obj f.snd)
  /-- Pairs of 2-morphisms are carried to pairs of 2-morphisms. -/
  two {i j : ι} {a b : A.rel.P.Obj i j} {f g : PairPredicates.Hom a b} {θ : f.fst ⟶ g.fst}
    {κ : f.snd ⟶ g.snd} (h : A.rel.two θ κ) :
    B.rel.two (((left.functor.fn i j).map _ _).map θ) (((right.functor.fn i j).map _ _).map κ)
  /-- The comparisons with the central functors belong together. -/
  iso (i : ι) (e : E) : B.rel.two (compatIso left i e).hom (compatIso right i e).hom

namespace Hom

variable {A B C : Related.{w, u} k ι E} (Φ : Hom A B)

/-- The strict functors of both sides. -/
def toMap : Map A.rel B.rel := ⟨Φ.left.functor, Φ.right.functor, Φ.obj, Φ.one⟩

/-- The value of a pair of endomorphisms of a unit. -/
def endMap (z : A.rel.gray.EndUnit i) : B.rel.gray.EndUnit i :=
  PairPredicates.Hom.mk (a := B.rel.unitObj i) (b := B.rel.unitObj i)
    ((Φ.left.functor.endMap i).obj z.fst) ((Φ.right.functor.endMap i).obj z.snd)
    (B.rel.P.one_castEnd (Φ.left.functor.obj_unit i) (Φ.right.functor.obj_unit i) (Φ.one z))

/-- The comparisons of a composite with the central functors belong together. -/
theorem iso_comp (Ψ : Hom B C) (i : ι) (e : E) :
    C.rel.two (compatIso (Φ.left ≫ Ψ.left) i e).hom (compatIso (Φ.right ≫ Ψ.right) i e).hom := by
  have h := C.rel.P.two_castEnd (Ψ.left.functor.obj_unit i) (Ψ.right.functor.obj_unit i)
    (Ψ.two (f := Φ.endMap (A.value i e)) (g := B.value i e) (Φ.iso i e))
  exact (congrArg₂ C.rel.two (CentralCat.comp_app Φ.left Ψ.left i e)
    (CentralCat.comp_app Φ.right Ψ.right i e)).mpr (C.rel.P.two_eqToHom _ _
      (C.rel.two_comp (f := Ψ.endMap (Φ.endMap (A.value i e))) (g := Ψ.endMap (B.value i e))
        (h := C.value i e) h (Ψ.iso i e)))

end Hom

instance : Category (Related.{w, u} k ι E) where
  Hom := Hom
  id A :=
    { left := 𝟙 A.left
      right := 𝟙 A.right
      obj := fun a => a.mem
      one := fun f => f.mem
      two := fun h => h
      iso := fun i e => A.rel.two_id (A.value i e) }
  comp Φ Ψ :=
    { left := Φ.left ≫ Ψ.left
      right := Φ.right ≫ Ψ.right
      obj := fun a => Ψ.obj (Φ.toMap.mapObj a)
      one := fun f => Ψ.one (Φ.toMap.mapHom f)
      two := fun {_ _ _ _ f g _ _} h => Ψ.two (f := Φ.toMap.mapHom f) (g := Φ.toMap.mapHom g)
        (Φ.two h)
      iso := Φ.iso_comp Ψ }
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- The first side. -/
def leftFunctor : Related.{w, u} k ι E ⥤ CentralCat.{w, u} k ι E where
  obj A := A.left
  map Φ := Φ.left

/-- The second side. -/
def rightFunctor : Related.{w, u} k ι E ⥤ CentralCat.{w, u} k ι E where
  obj A := A.right
  map Φ := Φ.right

end Related

end FurtherProofs.MultifusionClassification
