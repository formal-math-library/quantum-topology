/-
Tests for universal elements of functors to types.
-/
import Canon.Lemmas.HigherCat.CoherentYoneda
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Tests for universal elements

A universal element at `c` is the same as a corepresentation of the functor by `c` in Mathlib's
sense, and any two universal elements of a functor differ by exactly one isomorphism carrying one
to the other; the classifying arrows are determined by the element.  The generator of the free
group on one letter is universal for the underlying set of a group, and the trivial group has no
such element.  The functor of arrows out of `c` has the identity as one.  A constant functor on two
objects without arrows between them has none, and neither has a constant functor on a monoid with
two elements, be it a group or not.
-/

namespace HigherCat.UniversalElementSanity

open CategoryTheory

universe u v w

variable {C : Type w} [Category.{v} C]

/-- The identity is universal among the arrows out of `c`. -/
def identityElement (c : C) : UniversalElement (coyoneda.obj (Opposite.op c)) c where
  elt := 𝟙 c
  arrow := fun p => p
  map_arrow := fun p => Category.id_comp p
  arrow_map := fun f => Category.id_comp f

/-- A universal element gives a corepresentation. -/
def toCorepresentableBy {P : C ⥤ Type u} {c : C} (w : UniversalElement P c) :
    P.CorepresentableBy c where
  homEquiv {d} :=
    { toFun := fun f => P.map f w.elt
      invFun := w.arrow
      left_inv := w.arrow_map
      right_inv := w.map_arrow }
  homEquiv_comp g f := by simp

/-- A corepresentation gives a universal element. -/
def ofCorepresentableBy {P : C ⥤ Type u} {c : C} (e : P.CorepresentableBy c) :
    UniversalElement P c where
  elt := e.homEquiv (𝟙 c)
  arrow := fun p => e.homEquiv.symm p
  map_arrow := fun p => by
    rw [← e.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  arrow_map := fun f => by
    rw [← e.homEquiv_comp, Category.id_comp, Equiv.symm_apply_apply]

/-- A universal element exists exactly when the functor is corepresented. -/
theorem nonempty_iff_corepresentableBy (P : C ⥤ Type u) (c : C) :
    Nonempty (UniversalElement P c) ↔ Nonempty (P.CorepresentableBy c) :=
  ⟨fun ⟨w⟩ => ⟨toCorepresentableBy w⟩, fun ⟨e⟩ => ⟨ofCorepresentableBy e⟩⟩

/-- Two universal elements of one functor differ by exactly one isomorphism of their objects that
carries the first to the second. -/
theorem existsUnique_iso {P : C ⥤ Type u} {c c' : C} (w : UniversalElement P c)
    (w' : UniversalElement P c') : ∃! e : c ≅ c', P.map e.hom w.elt = w'.elt := by
  have back : ∀ {a b : C} (s : UniversalElement P a) (t : UniversalElement P b),
      s.arrow t.elt ≫ t.arrow s.elt = 𝟙 a := fun s t => by
    rw [← s.arrow_map (s.arrow t.elt ≫ t.arrow s.elt), ← s.arrow_map (𝟙 _)]
    simp [s.map_arrow, t.map_arrow]
  refine ⟨⟨w.arrow w'.elt, w'.arrow w.elt, back w w', back w' w⟩, w.map_arrow _, fun e h => ?_⟩
  ext
  exact (w.arrow_map e.hom).symm.trans (congrArg w.arrow h)

/-- The generator of the free group on one letter is universal for the underlying set of a
group. -/
noncomputable def freeGroupGenerator :
    UniversalElement (forget GrpCat.{0}) (GrpCat.of (FreeGroup Unit)) where
  elt := FreeGroup.of ()
  arrow := fun {G} (g : G) => GrpCat.ofHom (FreeGroup.lift fun _ : Unit => g)
  map_arrow := fun {G} (g : G) => FreeGroup.lift_apply_of (f := fun _ : Unit => g) (x := ())
  arrow_map := fun _ => GrpCat.hom_ext (FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of)

/-- The underlying set of a group has a universal element in the free group on one letter. -/
theorem nonempty_freeGroup :
    Nonempty (UniversalElement (forget GrpCat.{0}) (GrpCat.of (FreeGroup Unit))) :=
  ⟨freeGroupGenerator⟩

/-- For a universal element of the underlying set of a group, the arrow that classifies an element
`g` of a group sends the `n`-th power of the universal element to `g ^ n`. -/
theorem arrow_pow {c : GrpCat.{0}} (w : UniversalElement (forget GrpCat.{0}) c) {G : Type}
    [Group G] (g : G) (n : ℤ) :
    (w.arrow (d := GrpCat.of G) g).hom ((show c from w.elt) ^ n) = g ^ n :=
  (map_zpow _ _ n).trans (congrArg (· ^ n) (w.map_arrow (d := GrpCat.of G) g))

/-- The trivial group has no element that is universal for the underlying set of a group. -/
theorem not_nonempty_trivial_group :
    ¬ Nonempty (UniversalElement (forget GrpCat.{0}) (GrpCat.of PUnit.{1})) := fun ⟨w⟩ => by
  have h := w.map_arrow (d := GrpCat.of (Multiplicative (ZMod 2)))
    (Multiplicative.ofAdd (1 : ZMod 2))
  have hf : (w.arrow (d := GrpCat.of (Multiplicative (ZMod 2)))
      (Multiplicative.ofAdd (1 : ZMod 2))).hom w.elt = 1 := by
    rw [show w.elt = (1 : PUnit.{1}) from Subsingleton.elim _ _]
    exact map_one _
  exact Multiplicative.ofAdd.injective.ne (one_ne_zero : (1 : ZMod 2) ≠ 0) (h.symm.trans hf)

/-- Two objects without an arrow from `0` to `1` leave the constant functor without a universal
element at `0`. -/
theorem not_nonempty_two_objects :
    ¬ Nonempty (UniversalElement ((Functor.const (Discrete (Fin 2))).obj PUnit.{1})
      ⟨(0 : Fin 2)⟩) :=
  fun ⟨w⟩ => absurd (Discrete.eq_of_hom (w.arrow (d := ⟨(1 : Fin 2)⟩) PUnit.unit))
    (by decide)

/-- Two loops at the only object leave the constant functor without a universal element. -/
theorem not_nonempty_two_arrows :
    ¬ Nonempty (UniversalElement
      ((Functor.const (SingleObj (Multiplicative (ZMod 2)))).obj PUnit.{1})
      (SingleObj.star _)) := fun ⟨w⟩ => by
  have h := fun f => w.arrow_map (d := SingleObj.star _) f
  have h₀ := h (Multiplicative.ofAdd (0 : ZMod 2))
  have h₁ := h (Multiplicative.ofAdd (1 : ZMod 2))
  exact absurd (h₀.symm.trans h₁ : Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd.injective.ne zero_ne_one)

/-- One element and an arrow that absorbs all others: on the multiplicative monoid of `ℤ/2` the
constant functor has no universal element, though the arrow `0` carries its element to itself and
stays the same when it is followed by any other arrow. -/
theorem not_nonempty_absorbing_arrow :
    ¬ Nonempty (UniversalElement ((Functor.const (SingleObj (ZMod 2))).obj PUnit.{1})
      (SingleObj.star _)) := fun ⟨w⟩ => by
  have h := fun f => w.arrow_map (d := SingleObj.star _) f
  exact zero_ne_one (α := ZMod 2) ((h (0 : ZMod 2)).symm.trans (h (1 : ZMod 2)))

/-- The classifying arrows are no further choice: two universal elements at one object that are
the same element are equal. -/
theorem eq_of_elt_eq {P : C ⥤ Type u} {c : C} (w w' : UniversalElement P c)
    (h : w.elt = w'.elt) : w = w' := by
  have key : ∀ {d : C} (p : P.obj d), w.arrow p = w'.arrow p := fun p => by
    rw [← w'.arrow_map (w.arrow p), ← h, w.map_arrow]
  cases w
  cases w'
  cases h
  congr
  funext d p
  exact key p

end HigherCat.UniversalElementSanity
