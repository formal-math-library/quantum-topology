/-
The objects of degree one of the Drinfeld centre of twisted graded vector spaces.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.CenterLines
import Canon.Published.TwistedDouble.DegreeOne

/-!
# The objects of degree one in two versions

`TensorCat.VecG.centerDegreeOne` and `Published.TwistedDouble.degreeOne` are both the class of the
objects of the Drinfeld centre of `Vec_G^ω` all of whose basis vectors have degree `1`.

* `Published.Links.DegreeOne.centerDegreeOne_eq`: the equality of the two classes.
-/

universe u v

open TensorCat groupCohomology

namespace Published.Links.DegreeOne

/-- **The objects of degree one.** For every commutative ring `k` and every `3`-cocycle `ω` of a
group, the class `TensorCat.VecG.centerDegreeOne` of objects of the Drinfeld centre is the class
`Published.TwistedDouble.degreeOne`. -/
theorem centerDegreeOne_eq (k : Type u) [CommRing k] {G : Type v} [Group G]
    (ω : mulCocycles₃ G kˣ) : VecG.centerDegreeOne k ω = TwistedDouble.degreeOne ω :=
  rfl

end Published.Links.DegreeOne
