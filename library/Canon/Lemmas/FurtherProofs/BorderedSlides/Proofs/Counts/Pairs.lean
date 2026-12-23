/-
Generators with a new point after a slide.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Sites

/-!
# Generators with a new point

After a slide over a circle the generators with a point on the parallel come in pairs: the point on
the parallel and that on the circle change places along alpha edges.  In the first generator of a
pair the point on the parallel comes later, counted from the edge over which the curve is slid.

## Main definitions

* `FurtherProofs.BorderedSlides.circleLength`: the number of crossings on the circle.
* `FurtherProofs.BorderedSlides.circleDart`: the darts round the circle.
* `FurtherProofs.BorderedSlides.HasPoints`: the points of a generator on the parallel and on the
  circle.
* `FurtherProofs.BorderedSlides.IsFirst`: the first generators of the pairs.
* `FurtherProofs.BorderedSlides.crossDart`: back to the old map.
* `FurtherProofs.BorderedSlides.swapDart`: the parallel and the circle change places.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {t e : M.Dart}

/-- The number of crossings on the circle of `e`. -/
def circleLength (e : M.Dart) : ℕ := minimalPeriod (turn M) e

/-- The darts round the circle, on the side of `e`. -/
def circleDart (e : M.Dart) (i : ℕ) : M.side e := ⟨(turn M ^ i) e, by
  induction i with
  | zero => exact self_mem_side e
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, turn_apply]
    exact (sB_mem_side e).2 ((fA_mem_side e).2 ih)⟩

variable (h : (bare M).CanSlide t e)

/-- A generator with its point on the parallel at the crossing `i` and that on the circle at the
crossing `j`. -/
structure HasPoints (X : Set (slid h).Dart) (i j : ℕ) : Prop where
  /-- The crossing on the parallel. -/
  lt₁ : i < circleLength e
  /-- The crossing on the circle. -/
  lt₂ : j < circleLength e
  /-- The point on the parallel. -/
  mem₁ : newDart h (circleDart e i) true ∈ X
  /-- The point on the circle. -/
  mem₂ : oldDart h (circleDart e j) ∈ X

/-- A generator with a point on the parallel that comes later than its point on the circle. -/
def IsFirst (X : Set (slid h).Dart) : Prop := ∃ i j, j < i ∧ HasPoints h X i j

/-- The dart at the crossing of the old map on the same alpha curve. -/
def crossDart : (slid h).Dart → M.Dart
  | .inl x => x
  | .inr (x, false) => x
  | .inr (x, true) => M.fB x

open Classical in
/-- The parallel and the circle change places. -/
def swapDart : (slid h).Dart → (slid h).Dart
  | .inl x => if hx : x ∈ M.side e then newDart h ⟨x, hx⟩ false else
      if hx : M.fB x ∈ M.side e then newDart h ⟨M.fB x, hx⟩ true else oldDart h x
  | .inr (x, false) => oldDart h x
  | .inr (x, true) => oldDart h (M.fB x)

end FurtherProofs.BorderedSlides
