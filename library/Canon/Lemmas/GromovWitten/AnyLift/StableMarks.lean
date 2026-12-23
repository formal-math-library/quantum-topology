/-
Vertices without the genus-zero vertices of one or two parts or marked points.
-/
import Canon.Lemmas.GromovWitten.AnyLift.Marks

/-!
# Vertices with parts on the second axis in the place of marked points

At a vertex of localisation with flags on the first axis, flags on the second one are combinations
of marked points, but for the vertices of genus zero with one or two flags on the second axis alone.
Here these are left out.

## Main definitions

* `GromovWitten.AnyLift.unstableSeries`: the vertices of genus zero with at most two flags or marked
  points, none of them on the first axis.
* `GromovWitten.AnyLift.stableSeries`: the connected vertex without them.
-/

noncomputable section

open TopologicalVertex.HodgeSide

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

open Classical in
/-- **The unstable vertices**: genus zero, at most two flags or marked points, none of them on the
first axis. -/
def unstableSeries (w : Fin 3 → K) (M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) : LaurentSeries K :=
  if M.card ≤ 2 ∧ ∀ m, Sum.inl (0, m) ∉ M then
    HahnSeries.single (M.card - 2 : ℤ) ((markedSeries w M).coeff (M.card - 2))
  else 0

/-- The connected vertex without the unstable ones. -/
def stableSeries (w : Fin 3 → K) (M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)) : LaurentSeries K :=
  markedSeries w M - unstableSeries w M

@[simp]
theorem stableSeries_zero (w : Fin 3 → K) : stableSeries w 0 = 0 := by
  simp [stableSeries, unstableSeries]

end GromovWitten.AnyLift
