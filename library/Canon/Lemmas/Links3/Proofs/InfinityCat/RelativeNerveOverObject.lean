import Canon.Lemmas.Links3.Proofs.InfinityCat.RelativeNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.CocartesianEdge

/-!
# The simplices of a relative nerve over one object

The map from the simplices over an object `c` to the value of the diagram at `c` takes a simplex to
its last value.

## Main results

* `Published3.Links.RelativeNerves.ofOverObject_heq`: the map is given by last values.
-/

open CategoryTheory Opposite

namespace Published3.Links.RelativeNerves

/-- **The component of a simplex over one object is its last value.** -/
theorem ofOverObject_heq {I : Type} [SmallCategory I] {F : I ⥤ SSet.{0}} {c : I}
    {n : SimplexCategory} (s : (Canon.relativeNerve F).obj (op n))
    (h : s ∈ (Canon.RelativeNerve.overObject F c).obj (op n)) :
    (Canon.RelativeNerve.ofOverObject F c).app (op n) ⟨s, h⟩ ≍
      relativeNerve.lastValue (F := F) (n := n) ((relativeNerveIso F).hom.app (op n) s) :=
  toFibre_heq s h

end Published3.Links.RelativeNerves
