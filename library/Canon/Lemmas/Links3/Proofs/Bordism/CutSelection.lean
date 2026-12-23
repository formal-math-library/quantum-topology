import Canon.Bordism.Higher.Interval
import Canon.Lemmas.Bordism.Torus.StructuredSubset

/-!
# Selecting intervals in two directions

A cell of the bordisms in two directions has intervals in both directions at which it can be cut. A
pair of maps of levels selects some of them, `HigherBord.Cuts.select`. The families of intervals are
the vertices of the levels of the twofold simplicial space `HigherBord.IntN 2`, and the selection is
the structure map of this space.

## Main results

* `Published3.Links.CutSelection.select_eq_map`: the selection is the structure map.
* `Published3.Links.CutSelection.select_zero`, `Published3.Links.CutSelection.select_one`: in each
  of the two directions it is the structure map of the simplicial space of intervals.
-/

open CategoryTheory HigherBord HigherCat Opposite Simplicial

namespace Published3.Links.CutSelection

variable {a b a' b' : ℕ}

/-- **Selection of intervals.** The selection along a pair of maps of levels is the structure map of
the twofold simplicial space of intervals. -/
theorem select_eq_map (I : Cuts a b) (f : ⦋a'⦌ ⟶ ⦋a⦌) (g : ⦋b'⦌ ⟶ ⦋b⦌) :
    I.select f g =
      ((IntN 2).map ((cellIndexFunctor 1 2).map (f, g)).op).app (op ⦋0⦌) I :=
  rfl

/-- In the first direction the first map of levels selects the intervals. -/
theorem select_zero (I : Cuts a b) (f : ⦋a'⦌ ⟶ ⦋a⦌) (g : ⦋b'⦌ ⟶ ⦋b⦌) :
    I.select f g 0 = (Int.map f.op).app (op ⦋0⦌) (I 0) :=
  rfl

/-- In the second direction the second map of levels selects the intervals. -/
theorem select_one (I : Cuts a b) (f : ⦋a'⦌ ⟶ ⦋a⦌) (g : ⦋b'⦌ ⟶ ⦋b⦌) :
    I.select f g 1 = (Int.map g.op).app (op ⦋0⦌) (I 1) :=
  rfl

end Published3.Links.CutSelection
