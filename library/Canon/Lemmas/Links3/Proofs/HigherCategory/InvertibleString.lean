import Canon.Bridge.Proofs.HigherCat.InvertibleEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.StringSpace

/-!
# Invertible strings in the proofs and invertible arrows officially

A simplicial category `C` gives a simplicial space, the nerves of the groupoids of its objects and
isomorphisms.  The proofs call an object of `C` over the edge an invertible string when there are
two triangles for it in `C`; this says that it is an invertible arrow of the simplicial space.

## Main definitions and results

* `vertex`, `object`: the vertices of the simplicial space are the objects of `C`.
* `isInvertibleString_iff`: the invertible strings.
-/

open CategoryTheory Simplicial Opposite

namespace Published3.Links.InvertibleString

open Canon

variable {C : SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} {a : SimplexCategoryᵒᵖ}

/-- An object of the simplicial category as a vertex of the simplicial space. -/
def vertex (x : C.obj a) : ((columnSpace C (op ⦋0⦌)).obj a) _⦋0⦌ :=
  ComposableArrows.mk₀ (⟨ComposableArrows.mk₀ x⟩ : Core (ComposableArrows (C.obj a) 0))

/-- The object of a vertex of the simplicial space. -/
def object (s : ((columnSpace C (op ⦋0⦌)).obj a) _⦋0⦌) : C.obj a :=
  ((s : ComposableArrows (Core (ComposableArrows (C.obj a) 0)) 0).obj 0).of.obj 0

theorem object_surjective : Function.Surjective (object (C := C) (a := a)) :=
  fun x => ⟨vertex x, rfl⟩

/-- Two vertices lie in one component exactly if their objects are isomorphic. -/
theorem mk_eq_mk_iff (s t : ((columnSpace C (op ⦋0⦌)).obj a) _⦋0⦌) :
    SSet.π₀.mk s = SSet.π₀.mk t ↔ Nonempty (object s ≅ object t) := by
  refine (π₀_mk_eq_iff_nonempty_iso (C := Core (ComposableArrows (C.obj a) 0)) s t).trans ?_
  constructor
  · rintro ⟨e⟩
    exact ⟨((Core.inclusion _).mapIso e).app 0⟩
  · rintro ⟨e⟩
    exact ⟨Core.isoMk (ComposableArrows.isoMk₀ e)⟩

/-- **Invertible strings** are the invertible arrows of the simplicial space. -/
theorem isInvertibleString_iff (f : C.obj (op ⦋1⦌)) :
    IsInvertibleString C f ↔ HigherCat.IsInvertible (columnSpace C (op ⦋0⦌)) (vertex f) := by
  rw [← HigherCat.Bridge.isInvertibleEdge_iff fun _ => kanComplex_coreNerve _]
  simp only [SimplicialSpace.IsInvertibleEdge, mk_eq_mk_iff]
  exact and_congr
    (object_surjective.exists.trans (exists_congr fun _ => object_surjective.exists))
    (object_surjective.exists.trans (exists_congr fun _ => object_surjective.exists))

end Published3.Links.InvertibleString
