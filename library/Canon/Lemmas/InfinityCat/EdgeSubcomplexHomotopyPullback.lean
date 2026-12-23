import Canon.Lemmas.HigherCat.DiscreteFibration
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.InfinityCat.EdgeSubcomplexNerve
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Mapping spaces of subcategories are homotopy fibre products

Let `C'` be a subcategory of the homotopy category of a quasicategory `X`, and `X'` the simplicial
set of the simplices of `X` all of whose edges have their classes in `C'`.  The mapping space
`X'(x, y)` is the fibre product of `X(x, y)` and `C'(x, y)` over the set of morphisms of the
homotopy category.  As the sets are discrete, it is their fibre product up to homotopy too.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, Volume I, Chapter 1,
1.2.6.

## Main results

* `InfinityCat.exists_isHomotopyPullback_mapSpaceMap_wideSubcategory`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A fibre product of a Kan complex and a set over a set is a homotopy fibre product. -/
theorem isHomotopyPullback_of_isPullback_discrete {A K : SSet.{u}} {s t : Type u} {f : s ⟶ t}
    {m : A ⟶ K} {p : A ⟶ HigherCat.discrete.obj s} {c : K ⟶ HigherCat.discrete.obj t}
    (h : IsPullback m p c (HigherCat.discrete.map f)) (_ : K.KanComplex) :
    HigherCat.IsHomotopyPullback m p c (HigherCat.discrete.map f) :=
  have := HigherCat.fibration_discrete_map f
  .of_isWeakEquivalence_lift h.w
    (CobordismSingularities.Pullback.isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration h)

variable {X : SSet.{u}} {S : ObjectProperty (hoFunctor.obj X)}
  (W : MorphismProperty S.FullSubcategory) [W.IsMultiplicative]

/-- **Mapping spaces of a subcategory, as spaces.**  Let `C'` be the subcategory of the homotopy
category of a quasicategory `X` with the objects in `S` and the morphisms in `W`.  The mapping space
from `x` to `y` of the simplices of `X` all of whose edges have their classes in `C'` is the
homotopy fibre product of `X(x, y)` and `C'(x, y)` over the set of morphisms from `x` to `y` in the
homotopy category. -/
theorem exists_isHomotopyPullback_mapSpaceMap_wideSubcategory [Quasicategory X]
    (x y : (edgeSubcomplex X (edgesIn (morphismsOf W)) : SSet.{u}) _⦋0⦌)
    (hx : S (hoObj x.1)) (hy : S (hoObj y.1)) :
    ∃ p : (edgeSubcomplex X (edgesIn (morphismsOf W)) : SSet.{u}).mapSpace x y ⟶
        (Functor.const _).obj ((⟨⟨hoObj x.1, hx⟩⟩ : WideSubcategory W) ⟶ ⟨⟨hoObj y.1, hy⟩⟩),
      HigherCat.IsHomotopyPullback (mapSpaceMap (edgeSubcomplex X (edgesIn (morphismsOf W))).ι x y)
        p (mapSpaceClass x.1 y.1) ((Functor.const _).map (↾ fun f => f.hom.hom)) := by
  obtain ⟨p, hp⟩ := exists_isPullback_mapSpaceMap_wideSubcategory W x y hx hy
  exact ⟨p, isHomotopyPullback_of_isPullback_discrete hp (underObjects.kanComplex_mapSpace _ _)⟩

end InfinityCat
