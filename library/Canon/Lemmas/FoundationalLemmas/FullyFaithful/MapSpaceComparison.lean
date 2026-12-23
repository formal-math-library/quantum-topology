import Canon.AlgebraicTopology.Quasicategory.FullyFaithful
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces

/-!
# Fully faithful functors and mapping spaces

`SSet.homSpace` and `SSet.mapSpace` are the same pullback, so on quasicategories
`SSet.Quasicategory.IsFullyFaithful` agrees with `InfinityCat.IsFullyFaithful`.

## Main results

* `FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat`, with its two directions
  `InfinityCat.IsFullyFaithful.toQuasicategory` and
  `SSet.Quasicategory.IsFullyFaithful.toInfinityCat`
-/

universe u

open CategoryTheory

namespace FoundationalLemmas.FullyFaithful

/-- A functor of quasicategories is fully faithful for `SSet.Quasicategory.IsFullyFaithful`
exactly when it is for `InfinityCat.IsFullyFaithful`. -/
theorem isFullyFaithful_iff_infinityCat {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) :
    SSet.Quasicategory.IsFullyFaithful f ↔ InfinityCat.IsFullyFaithful f :=
  (InfinityCat.isFullyFaithful_iff (F := f)).symm

end FoundationalLemmas.FullyFaithful

open FoundationalLemmas.FullyFaithful (isFullyFaithful_iff_infinityCat)

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y}

theorem InfinityCat.IsFullyFaithful.toQuasicategory (h : InfinityCat.IsFullyFaithful f) :
    SSet.Quasicategory.IsFullyFaithful f :=
  (isFullyFaithful_iff_infinityCat f).2 h

theorem SSet.Quasicategory.IsFullyFaithful.toInfinityCat
    (h : SSet.Quasicategory.IsFullyFaithful f) : InfinityCat.IsFullyFaithful f :=
  (isFullyFaithful_iff_infinityCat f).1 h
