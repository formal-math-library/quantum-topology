/-
Equality of link types.
-/
import Canon.Published3.Knot.LinkType

/-!
# Equality of link types

Link types are equal exactly when the links are equivalent.
-/

open scoped Manifold ContDiff

namespace Published3.LinkType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Two links have the same type exactly when they are equivalent. -/
theorem mk_eq_mk_iff {L L' : Knot.Link I M n} : mk L = mk L' ↔ L.Equivalent L' := Quotient.eq

/-- Every link type is the type of a link. -/
theorem mk_surjective : Function.Surjective (mk : Knot.Link I M n → LinkType I M n) :=
  Quotient.mk_surjective

end Published3.LinkType
