/-
Points joined to the basepoint of a frame across lower circles only.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Frame

/-!
# Points joined to the basepoint off the bands

A winding moves the upper circles in the bands of its frame.  A point joined to the basepoint by a
connected set off these bands is separated from it by lower circles alone, so the periodic domains
have the same values there for every winding.

## Main definitions

* `FloerTheory.TorsionNonvanishing.WindFrame.IsJoined`: these points.
-/

open Set HeegaardFloer Manifold3

namespace FloerTheory.TorsionNonvanishing

/-- The point `w` is *joined to the basepoint off the bands* of the frame: it is off the dual bands
and the lower circles, and a connected set from the basepoint to it crosses lower circles only. -/
structure WindFrame.IsJoined {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ}
    (F : WindFrame X d k) (w : X) : Prop where
  /-- It is off the lower circles. -/
  notMem_lower : w ∉ circleSet F.lower
  /-- It is off the dual bands. -/
  ne_dual : ∀ i (p : ℝ × ℝ), |p.2| < 1 → F.dual i p ≠ w
  /-- It is joined to the basepoint. -/
  exists_joined : ∃ C : Set X, IsPreconnected C ∧ F.z ∈ C ∧ w ∈ C ∧
    (∀ j (p : ℝ × ℝ), |p.2| < 1 → F.band j p ∉ C) ∧
    ∀ i (p : ℝ × ℝ), |p.2| < 39 / 40 → F.dual i p ∉ C

end FloerTheory.TorsionNonvanishing
