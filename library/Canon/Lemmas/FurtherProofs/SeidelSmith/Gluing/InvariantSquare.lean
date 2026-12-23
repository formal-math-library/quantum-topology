/-
The square of the differential of data for the symplectic Khovanov cohomology.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.Finiteness
import Canon.SymplecticKhovanov.Invariant.Data

/-!
# The square of the differential of data for a braid

## Main results

* `SeidelSmith.differential_comp_differential`
-/

open Braid SymplecticKhovanov

namespace SeidelSmith

/-- **The square of the Floer differential is zero** for all data of a braid. -/
theorem differential_comp_differential {n : ℕ} {β : BraidGroup n} (D : InvariantData n β) :
    D.floer.differential ∘ₗ D.floer.differential = 0 :=
  FurtherNotions.KahlerFloer.differential_comp_self D.floer

end SeidelSmith
