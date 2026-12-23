/-
Sweeping a plane web by a tilted height.
-/
import Canon.LinkPoly.FoamEvaluation.Web
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumns
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Sweeps of plane webs

The height `y - ε x` sweeps a web upwards.  If it separates the end points and at each of them at
most two segments go up and at most two go down, every end point is a passage, a merge, a cap, a
split or a cup.  The number of an event is that of the strands left of it at its height, and the
heights of the regions are those for which a segment going up has the greater one on its left.

## Main definitions

* `GlFoam.PlaneWeb.level`: the tilted height.
* `GlFoam.PlaneWeb.IsSweep`: a height that is generic for a web.
* `GlFoam.PlaneWeb.eventAt`: the event at an end point.
* `GlFoam.PlaneWeb.HasSweep`: the events of a web in the order of their heights.
-/

namespace GlFoam

namespace PlaneWeb

/-- The height along which a web is swept. -/
def level (ε : ℝ) (p : ℝ × ℝ) : ℝ := p.2 - ε * p.1

variable (Γ : PlaneWeb) (ε : ℝ)

/-- The thickness of a segment, negative if the segment runs down. -/
noncomputable def signedThickness (e : Fin Γ.numEdges) : ℤ :=
  if level ε (Γ.tail e) < level ε (Γ.head e) then Γ.thickness e else -(Γ.thickness e : ℤ)

/-- The change of the abscissa along a segment for each unit of height. -/
noncomputable def slope (e : Fin Γ.numEdges) : ℝ :=
  ((Γ.head e).1 - (Γ.tail e).1) / (level ε (Γ.head e) - level ε (Γ.tail e))

/-- The abscissa at which a segment, or its line, is at the height `c`. -/
noncomputable def abscissa (c : ℝ) (e : Fin Γ.numEdges) : ℝ :=
  (Γ.tail e).1 + (c - level ε (Γ.tail e)) * Γ.slope ε e

open Classical in
/-- The segments that pass the height `c` between their ends. -/
noncomputable def crossing (c : ℝ) : Finset (Fin Γ.numEdges) :=
  Finset.univ.filter fun e =>
    level ε (Γ.tail e) < c ∧ c < level ε (Γ.head e) ∨
      level ε (Γ.head e) < c ∧ c < level ε (Γ.tail e)

open Classical in
/-- The segments at a point that go up from it. -/
noncomputable def upperEnds (p : ℝ × ℝ) : Finset (Fin Γ.numEdges) :=
  Finset.univ.filter fun e =>
    Γ.tail e = p ∧ level ε p < level ε (Γ.head e) ∨ Γ.head e = p ∧ level ε p < level ε (Γ.tail e)

open Classical in
/-- The segments at a point that go down from it. -/
noncomputable def lowerEnds (p : ℝ × ℝ) : Finset (Fin Γ.numEdges) :=
  Finset.univ.filter fun e =>
    Γ.tail e = p ∧ level ε (Γ.head e) < level ε p ∨ Γ.head e = p ∧ level ε (Γ.tail e) < level ε p

open Classical in
/-- The segments that pass the height of a point to the left of it. -/
noncomputable def strandsBefore (p : ℝ × ℝ) : Finset (Fin Γ.numEdges) :=
  (Γ.crossing ε (level ε p)).filter fun e => Γ.abscissa ε (level ε p) e < p.1

/-- The height of the region just left of a point. -/
noncomputable def heightBefore (p : ℝ × ℝ) : ℤ :=
  -∑ e ∈ Γ.strandsBefore ε p, Γ.signedThickness ε e

open Classical in
/-- The height of the region just right of the leftmost segment that goes up from a point. -/
noncomputable def heightAbove (p : ℝ × ℝ) : ℤ :=
  Γ.heightBefore ε p - ∑ e ∈ (Γ.upperEnds ε p).filter
    (fun e => ∀ e' ∈ Γ.upperEnds ε p, Γ.slope ε e ≤ Γ.slope ε e'), Γ.signedThickness ε e

/-- The event at a point, none where one segment comes from below and one goes up. -/
noncomputable def eventAt (p : ℝ × ℝ) : Option SliceEvent :=
  match (Γ.lowerEnds ε p).card, (Γ.upperEnds ε p).card with
  | 2, 1 => some (.merge (Γ.strandsBefore ε p).card)
  | 2, 0 => some (.cap (Γ.strandsBefore ε p).card)
  | 1, 2 => some (.split (Γ.strandsBefore ε p).card (Γ.heightAbove ε p))
  | 0, 2 => some (.cup (Γ.strandsBefore ε p).card (Γ.heightAbove ε p))
  | _, _ => none

/-- The height separates the end points, and at each at most two segments go up and at most two
go down. -/
structure IsSweep : Prop where
  /-- End points have different heights. -/
  injOn : Set.InjOn (level ε) (Γ.points : Set (ℝ × ℝ))
  /-- At most two segments go up from a point. -/
  upper : ∀ p, (Γ.upperEnds ε p).card ≤ 2
  /-- At most two segments go down from a point. -/
  lower : ∀ p, (Γ.lowerEnds ε p).card ≤ 2

/-- The web is swept through the events `es`, in this order. -/
def HasSweep (es : List SliceEvent) : Prop :=
  Γ.IsSweep ε ∧ ∃ l : List (ℝ × ℝ), (∀ p, p ∈ l ↔ p ∈ Γ.points) ∧
    l.Pairwise (fun p q => level ε p < level ε q) ∧ l.filterMap (Γ.eventAt ε) = es

end PlaneWeb

end GlFoam
