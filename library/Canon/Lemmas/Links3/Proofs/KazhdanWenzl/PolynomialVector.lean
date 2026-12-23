import Canon.Lemmas.KazhdanWenzl.BCD.Classical.Reductive

/-!
# The vector representation among the polynomial representations

`TubaWenzl.polyVector ι` is an object of the category of polynomial representations of a group of
matrices; the official `FDRep.vector ι` is an object of the category of all its finite-dimensional
representations.

## Main results

* `Published3.Links.polyVector_obj`: the inclusion of the first category in the second one takes the
  one object to the other.
-/

universe u

namespace Published3.Links

/-- **The vector representation.**  The polynomial vector representation of a group of matrices is
the official vector representation, with the proof that it is polynomial. -/
theorem polyVector_obj {k : Type u} [Field k] [Infinite k] {G : Type u} [Group G] {n : Type}
    [Fintype n] [DecidableEq n] (ι : G →* Matrix n n k) :
    (FDRep.IsPolynomial ι).ι.obj (TubaWenzl.polyVector ι) = FDRep.vector ι :=
  rfl

end Published3.Links
