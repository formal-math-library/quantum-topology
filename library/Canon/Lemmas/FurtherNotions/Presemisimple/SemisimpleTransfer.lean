/-
Semisimple categories along an additive equivalence.
-/
import Canon.CategoryTheory.Linear.Semisimple
import Canon.Lemmas.BraidRep.SimpleMap
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Semisimple categories along an additive equivalence

* `FurtherNotions.Presemisimple.isSemisimpleObject_obj`: an additive equivalence sends a direct sum of
  simple objects to a direct sum of simple objects.
* `FurtherNotions.Presemisimple.isSemisimpleCategory_of_isEquivalence`: a category equivalent to a
  semisimple category by an additive functor is semisimple.
-/

namespace FurtherNotions.Presemisimple

open CategoryTheory Limits

universe v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D] (F : C ⥤ D) [F.IsEquivalence] [F.Additive]

/-- An additive equivalence sends a finite direct sum of simple objects to an object isomorphic to
a finite direct sum of simple objects. -/
theorem isSemisimpleObject_obj {X : C} (h : IsSemisimpleObject X) {Y : D} (i : F.obj X ≅ Y) :
    IsSemisimpleObject Y := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h
  refine ⟨n, F.obj ∘ S, F.mapBicone b, fun j => (BraidRep.simple_map_iff F (S j)).2 (hS j),
    ⟨isBilimitOfTotal _ ?_⟩, ⟨F.mapIso e ≪≫ i⟩⟩
  have h1 := congrArg F.map (IsBilimit.total hb)
  rw [F.map_sum, F.map_id] at h1
  exact (Finset.sum_congr rfl fun j _ => (F.map_comp (b.π j) (b.ι j)).symm).trans h1

include F in
/-- A category equivalent to a semisimple category by an additive functor is semisimple. -/
theorem isSemisimpleCategory_of_isEquivalence (h : IsSemisimpleCategory C) :
    IsSemisimpleCategory D :=
  have : HasFiniteProducts D := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence F.inv⟩
  { isSemisimpleObject := fun Y =>
      isSemisimpleObject_obj F (h.isSemisimpleObject _) (F.objObjPreimageIso Y)
    comp_ne_zero := fun {X Y Z} hX hY hZ {f g} hf hg hfg => by
      have hs : ∀ W : D, Simple W → Simple (F.inv.obj W) :=
        fun W => (BraidRep.simple_map_iff F.inv W).2
      have := hs X hX
      have := hs Y hY
      have := hs Z hZ
      refine h.comp_ne_zero (mt F.inv.map_eq_zero_iff.1 hf) (mt F.inv.map_eq_zero_iff.1 hg) ?_
      rw [← F.inv.map_comp, hfg, F.inv.map_zero]
    toHasFiniteBiproducts := HasFiniteBiproducts.of_hasFiniteProducts
    toIsIdempotentComplete := (Idempotents.isIdempotentComplete_iff_of_equivalence
      F.asEquivalence).1 h.toIsIdempotentComplete }

end FurtherNotions.Presemisimple
