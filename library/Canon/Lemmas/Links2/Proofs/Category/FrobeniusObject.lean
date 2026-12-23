import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Other.Proofs.Category.Frobenius.Basic

/-!
# Frobenius objects: the proofs' version and the official one

The proofs take a monoid and a comonoid structure on one object as given and ask, as a
proposition, for the two Frobenius equations. The official version bundles the two structures with
the equations. The two agree for every object of every monoidal category, and so do their
morphisms. Hence the proofs' category of Frobenius algebras over a commutative ring is the official
category of Frobenius objects among its modules, and likewise for the commutative ones.

## Main results

* `isFrobeniusObj_iff`: the proofs' condition holds exactly if the given monoid and comonoid are
  those of an official Frobenius object.
* `frobeniusObjEquiv`: the same as a one-to-one correspondence of structures.
* `isFrobeniusHom_iff`: the two notions of morphism agree.
* `frobeniusAlgebraEquivalence`, `commFrobeniusAlgebraEquivalence`: the categories agree.
-/

open CategoryTheory MonoidalCategory

namespace Published2.Links.Category

universe v u

section Objects

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A monoid and a comonoid structure on one object satisfy the proofs' Frobenius condition exactly
if they are the monoid and the comonoid of an official Frobenius object. -/
theorem isFrobeniusObj_iff (X : C) [m : MonObj X] [c : ComonObj X] :
    Canon.IsFrobeniusObj X ↔ ∃ F : FrobeniusObj X, F.toMonObj = m ∧ F.toComonObj = c := by
  constructor
  · intro h
    exact ⟨{ toMonObj := m
             toComonObj := c
             mul_comul := h.comul_left_mul.symm
             mul_comul' := h.comul_right_mul.symm }, rfl, rfl⟩
  · rintro ⟨F, rfl, rfl⟩
    exact ⟨F.mul_comul'.symm, F.mul_comul.symm⟩

/-- The monoid and the comonoid of an official Frobenius object satisfy the proofs' condition. -/
theorem isFrobeniusObj_of_frobeniusObj (X : C) [F : FrobeniusObj X] : Canon.IsFrobeniusObj X :=
  (isFrobeniusObj_iff X).2 ⟨F, rfl, rfl⟩

/-- The proofs' Frobenius structures on an object, a monoid and a comonoid with the Frobenius
condition, correspond one to one to the official ones with the same monoid and comonoid. -/
def frobeniusObjEquiv (X : C) :
    {p : MonObj X × ComonObj X // @Canon.IsFrobeniusObj C _ _ X p.1 p.2} ≃ FrobeniusObj X where
  toFun p :=
    { toMonObj := p.1.1
      toComonObj := p.1.2
      mul_comul := p.2.comul_left_mul.symm
      mul_comul' := p.2.comul_right_mul.symm }
  invFun F := ⟨(F.toMonObj, F.toComonObj), isFrobeniusObj_of_frobeniusObj X⟩

/-- Between official Frobenius objects, the proofs' Frobenius morphisms are the official ones. -/
theorem isFrobeniusHom_iff {X Y : C} [FrobeniusObj X] [FrobeniusObj Y] (f : X ⟶ Y) :
    Canon.IsFrobeniusHom f ↔ CategoryTheory.IsFrobeniusHom f :=
  ⟨fun h => { toIsMonHom := h.toIsMonHom, toIsComonHom := h.toIsComonHom },
    fun h => { toIsMonHom := h.toIsMonHom, toIsComonHom := h.toIsComonHom }⟩

end Objects

section Algebras

variable (k : Type u) [CommRing k]

/-- A Frobenius algebra of the proofs, as an official Frobenius object among modules. -/
def toFrob (A : Canon.FrobeniusAlgebra k) : Frob.Obj (ModuleCat.{u} k) where
  X := A.X
  frob := frobeniusObjEquiv A.X ⟨(A.mon, A.comon), A.isFrobenius⟩

/-- An official Frobenius object among modules, as a Frobenius algebra of the proofs. -/
def ofFrob (A : Frob.Obj (ModuleCat.{u} k)) : Canon.FrobeniusAlgebra k where
  X := A.X
  isFrobenius := isFrobeniusObj_of_frobeniusObj A.X

/-- The proofs' category of Frobenius algebras over a commutative ring is the official category of
Frobenius objects in the category of modules. Objects and morphisms keep their underlying modules
and linear maps. -/
def frobeniusAlgebraEquivalence : Canon.FrobeniusAlgebra k ≌ Frob.Obj (ModuleCat.{u} k) where
  functor :=
    { obj := toFrob k
      map := fun {A B} f =>
        { hom := f.hom
          isFrobeniusHom := (isFrobeniusHom_iff (X := (toFrob k A).X) (Y := (toFrob k B).X)
            f.hom).1 f.isFrobeniusHom_hom } }
  inverse :=
    { obj := ofFrob k
      map := fun f =>
        { hom := f.hom
          isFrobeniusHom_hom := (isFrobeniusHom_iff f.hom).2 f.isFrobeniusHom } }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The proofs' category of commutative Frobenius algebras over a commutative ring is the official
category of commutative Frobenius objects in the category of modules. -/
def commFrobeniusAlgebraEquivalence :
    Canon.CommFrobeniusAlgebra k ≌ CommFrob.Obj (ModuleCat.{u} k) where
  functor :=
    { obj := fun A => { toObj := toFrob k A.obj, comm := A.property }
      map := fun f => InducedCategory.homMk ((frobeniusAlgebraEquivalence k).functor.map f.hom) }
  inverse :=
    { obj := fun A => ⟨ofFrob k A.toObj, A.comm⟩
      map := fun f => ObjectProperty.homMk ((frobeniusAlgebraEquivalence k).inverse.map f.hom) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end Algebras

end Published2.Links.Category
