/-
Knots in three-space as links with one component.
-/
import Canon.Lemmas.FiniteTypeBound.PrimitiveInvariantCount

/-!
# Knots in three-space

The type `Vassiliev.R3Knot` of the knots on which invariants of finite type are counted is that of
the official links `Knot.Link` with one component in Euclidean three-space.
-/

open scoped Manifold

namespace Published2.Links.Vassiliev

/-- **The knots agree**: a knot in three-space is an official parametrized link with one component
in `ℝ³`. -/
theorem r3Knot_eq : Vassiliev.R3Knot = Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  rfl

end Published2.Links.Vassiliev
