import Canon.Lemmas.BorderedKnot.Invariance.FarCrossings.Passing

/-!
# The operations of a crossing of either kind

`BorderedKnot.CrossingLocal.kindOp` gives the operations of the bimodule of a crossing whose kind is
a parameter.  For the positive kind they are those of `BorderedKnot.positiveCrossing`, for the
negative kind those of `BorderedKnot.negativeCrossing`.

## Main results

* `Published3.Links.BorderedKnot.kindOp_false_eq`, `Published3.Links.BorderedKnot.kindOp_true_eq`
-/

namespace Published3.Links.BorderedKnot

open _root_.BorderedKnot

variable {m k i : ℕ}

/-- The operations of a crossing of negative kind are those of the negative crossing, for all
generators and inputs. -/
theorem kindOp_false_eq (S : Finset ℕ) (X : CrossingState m k i) (as : List (PureElement m k S))
    (Y : CrossingState m k i) :
    CrossingLocal.kindOp false S X as Y = (negativeCrossing m k S i).op X as Y :=
  rfl

/-- The operations of a crossing of positive kind are those of the positive crossing, for all
generators and inputs. -/
theorem kindOp_true_eq (S : Finset ℕ) (X : CrossingState m k i) (as : List (PureElement m k S))
    (Y : CrossingState m k i) :
    CrossingLocal.kindOp true S X as Y = (positiveCrossing m k S i).op X as Y :=
  rfl

end Published3.Links.BorderedKnot
