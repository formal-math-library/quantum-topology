import Canon.CategoryTheory.Enriched.Singular

/-!
# The composition of simplices in the singular simplicial category

* `singular_eComp_apply`: the composite of two simplices of the spaces of morphisms of a topological
  category is their composite at every point of the simplex.
-/

universe v u

open CategoryTheory

namespace Published2.CoherentDiagram

theorem singular_eComp_apply {C : Type u} [EnrichedCategory TopCat.{v} C]
    (c d e : SingularSimplicialCategory C) (n : SimplexCategoryᵒᵖ) (a : (c ⟶[SSet.{v}] d).obj n)
    (b : (d ⟶[SSet.{v}] e).obj n) (y : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    TopCat.toSSetObjEquiv (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) c e) n
        ((eComp SSet.{v} c d e).app n (a, b)) y =
      eComp TopCat.{v} (C := C) c d e
        (TopCat.toSSetObjEquiv (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) c d) n a y,
          TopCat.toSSetObjEquiv (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) d e) n b y) :=
  congrArg (fun g => eComp TopCat.{v} (C := C) c d e (g.hom (ULift.up y)))
    (TopCat.toSSet_μ_app_down (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) c d)
      (EnrichedCategory.Hom (V := TopCat.{v}) (C := C) d e) n (a, b))

end Published2.CoherentDiagram
