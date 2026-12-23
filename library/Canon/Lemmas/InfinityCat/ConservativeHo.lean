import Canon.InfinityCat.Conservative
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# Conservative functors on homotopy categories

A conservative functor of quasicategories reflects isomorphisms on homotopy categories.

## Main results

* `InfinityCat.IsConservative.reflectsIsomorphisms_hoFunctor`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A conservative functor of quasicategories reflects isomorphisms on homotopy categories. -/
theorem IsConservative.reflectsIsomorphisms_hoFunctor {X Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] {F : X ⟶ Y} (hF : IsConservative F) :
    (hoFunctor.map F).toFunctor.ReflectsIsomorphisms := by
  refine ⟨fun {a b} m hm => ?_⟩
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
  obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq m
  exact (isInvertibleEdge_iff_isIso_class c).1
    (hF c ((isInvertibleEdge_iff_isIso_class (c.map F)).2 hm))

end InfinityCat
