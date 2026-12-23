import Canon.DerivedGeometry.SchemePoints

/-!
# The points of a scheme over a field on algebras

## Main definitions

* `LanglandsStatement.ProjectiveLine.pointsFunctorOf`
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable (k : Type u) [Field k]

/-- The points of a scheme over the base on algebras. -/
abbrev pointsFunctorOf (X : Over (Spec (CommRingCat.of k))) : CommAlgCat.{u} k ⥤ Type u :=
  (Scheme.schemePoints (CommRingCat.of k)).obj X

end LanglandsStatement.ProjectiveLine

end
