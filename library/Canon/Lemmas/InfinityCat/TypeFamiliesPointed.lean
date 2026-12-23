/-
The types under disjoint union are their own pointed objects.
-/
import Canon.HigherCat.PointedMorita
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.PointedObjects
import Canon.Lemmas.InfinityCat.TypeFamiliesMonoidal

/-!
# Pointed objects of the types under disjoint union

The unit object of the types under disjoint union is the empty type, which is initial, so every
type has exactly one pointing and the types are their own pointed objects, although they are
not a poset.

## Main definitions and results

* `InfinityCat.TypeFam.unitHom`: the morphism from the empty family to the family of the empty
  type, over the map from `{*}` to `{*, 1}`.
* `InfinityCat.TypeFam.isPointedObjects_id`: the types are their own pointed objects.
-/

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace TypeFam

/-- The morphism from the empty family of types to the family of the one type `PEmpty`, over
the map from `{*}` to `{*, 1}`. -/
def unitHom : (fam 0).obj (fun i => i.elim0) ⟶ single.obj PEmpty :=
  ⟨(FinPtd.fold.{1} 0, fun _ => none), fun x => x.1.elim0⟩

/-- The edge of `unitHom` is coCartesian: the empty type is the empty disjoint union. -/
theorem isCoCartesianEdge_unitHom :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ unitHom) :=
  isCoCartesianEdge_of_bijective _ fun y => y.2.elim

/-- The types under disjoint union are their own symmetric monoidal infinity-category of
pointed objects: the unit, the empty type, is initial. -/
theorem isPointedObjects_id : IsPointedObjects proj proj (𝟙 _) :=
  (isPointedObjects_id_iff proj).2
    ⟨ComposableArrows.mk₁ unitHom, underlyingIso.hom.app _ (nerveEquiv.symm PEmpty),
      nerveMap_app_mk₁ index unitHom, isCoCartesianEdge_unitHom,
      ComposableArrows.ext₀ rfl,
      (isStronglyInitial_app_iff_of_isIso underlyingIso.hom _).2
        fun n σ hσ => nerve_boundary_extension_of_isInitial Types.isInitialPEmpty n σ hσ⟩

end TypeFam

end InfinityCat
