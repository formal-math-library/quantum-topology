/-
The empty curve.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Basic

/-!
# The empty curve

The empty curve `∅ : Curve M` in an open subset `M` of the plane.
-/

open Set TopologicalSpace

namespace FurtherNotions.AnnularCobordism

variable {M : Opens ℂ}

/-- The curve without points. -/
instance : EmptyCollection (Curve M) :=
  ⟨⟨∅, isCompact_empty, empty_subset _, fun _ h => h.elim⟩⟩

/-- The empty curve has no points. -/
@[simp]
theorem carrier_empty : (∅ : Curve M).carrier = ∅ := rfl

end FurtherNotions.AnnularCobordism
