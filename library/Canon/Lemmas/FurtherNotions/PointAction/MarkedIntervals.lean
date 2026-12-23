/-
The intervals of the banded points of a surface and their centres.
-/
import Canon.WRT.BandedPoints

/-!
# The intervals of the banded points and their centres

A surface with banded points has the union of the intervals, a compact set, and the finite set of
their centres.

## Main definitions

* `FurtherNotions.PointAction.intervalSet P`: the union of the intervals.
* `FurtherNotions.PointAction.markedPoints P`: the centres of the intervals.
-/

open Set
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

variable {S : BordismB.ExtendedSurface} (P : WRT.BandedPoints S)

/-- The union of the intervals of the banded points. -/
def intervalSet : Set S.surface.carrier :=
  ⋃ i, P.interval i '' Icc (-1) 1

/-- The centres of the intervals of the banded points. -/
def markedPoints : Set S.surface.carrier :=
  range fun i => P.interval i 0

/-- A point of the union of the intervals lies in one of them. -/
theorem mem_intervalSet {x : S.surface.carrier} :
    x ∈ intervalSet P ↔ ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, P.interval i t = x := by
  simp [intervalSet]

/-- The centres lie in the intervals. -/
theorem markedPoints_subset_intervalSet : markedPoints P ⊆ intervalSet P := by
  rintro _ ⟨i, rfl⟩
  exact (mem_intervalSet P).2 ⟨i, 0, by norm_num, rfl⟩

/-- The union of the intervals is compact. -/
theorem isCompact_intervalSet : IsCompact (intervalSet P) :=
  isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn (P.contMDiffOn_interval i).continuousOn

/-- The union of the intervals is closed. -/
theorem isClosed_intervalSet : IsClosed (intervalSet P) :=
  (isCompact_intervalSet P).isClosed

/-- There are finitely many centres. -/
theorem finite_markedPoints : (markedPoints P).Finite :=
  finite_range _

/-- The set of the centres is closed. -/
theorem isClosed_markedPoints : IsClosed (markedPoints P) :=
  (finite_markedPoints P).isClosed

end FurtherNotions.PointAction
