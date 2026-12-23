/-
The ends of bordisms from the time one on.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SliceEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Later

/-!
# Late ends of bordisms

The ends of models of a bordism are the ends of the bordism from the time one on.

## Main definitions

* `FurtherProofs.MonopoleKnot.FramedSlice.metricSlice`: a slice with its metric.
* `FurtherProofs.MonopoleKnot.Bordism.lateEnds`: the ends from the time one on.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The slice `Y` with its metric. -/
def FramedSlice.metricSlice (Y : FramedSlice) : MetricSlice (𝓡 3) 3 where
  Slice := Y.Slice
  frame := Y.metric

namespace Bordism

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}

/-- **The ends** of the bordism `X` from the time one on. -/
def lateEnds (X : Bordism Y Y') : MetricSlice.Ends X.frame
    (fun k => (Sum.elim Y Y' k).metricSlice) (Sum.elim (fun _ => -1) fun _ => 1) :=
  let e : ∀ k, (Sum.elim Y Y' k).EndOf X.frame (Sum.elim (fun _ => -1) (fun _ => 1) k) :=
    Sum.rec (X.later zero_le_one).incoming (X.later zero_le_one).outgoing
  { sign_mul_self := by rintro (i | i) <;> norm_num
    map := fun k => (e k).map
    mem_source_map := fun k => (e k).mem_source_map
    isIdentification := fun k => (e k).isIdentification
    time := fun x => X.time x - 1
    isEndSystem := by
      refine (congrArg (IsEndSystem (T := X.frame) fun x => X.time x - 1) (funext fun k => ?_)).mp
        (X.later zero_le_one).isEndSystem
      rcases k with i | i <;> rfl }

variable (X : Bordism Y Y')

theorem lateEnds_map_inl (i : Fin m) (p : ℝ × (Y i).Slice) :
    X.lateEnds.map (.inl i) p = (X.incoming i).map (p.1 - 1, p.2) :=
  congrArg (fun t => (X.incoming i).map (p.1 + t, p.2)) (neg_one_mul 1)

theorem lateEnds_map_inr (i : Fin n) (p : ℝ × (Y' i).Slice) :
    X.lateEnds.map (.inr i) p = (X.outgoing i).map (p.1 + 1, p.2) :=
  congrArg (fun t => (X.outgoing i).map (p.1 + t, p.2)) (one_mul 1)

end Bordism

end FurtherProofs.MonopoleKnot
