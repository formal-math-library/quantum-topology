import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Schemes of finite type over a field

A scheme of finite type over a field is a noetherian space.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X : Scheme.{u}}

/-- A scheme of finite type over a field is a noetherian space. -/
theorem noetherianSpace_of_locallyOfFiniteType {k : Type u} [Field k] [CompactSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] : NoetherianSpace X := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  infer_instance

end ComparisonTheorems.GeometricCanonicalBasis
