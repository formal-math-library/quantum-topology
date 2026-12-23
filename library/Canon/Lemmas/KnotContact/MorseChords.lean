/-
Nondegenerate critical points of the distance on a knot, without a condition on collinear points.
-/
import Canon.KnotContact.LinkChord
import Canon.Lemmas.KnotContact.FlowLines

/-!
# Chords that are nondegenerate one by one

The Reeb chords of the unit conormal lift of a knot are the critical points of the squared distance
on pairs of its points.  Along a family of knots these critical points can stay nondegenerate while
three points of the knot come to lie on one common normal, so the lemmas on families use the
condition on the single chords.  It is the one that `KnotContact.HasNondegenerateChords` puts on
the second derivatives.

## Main definitions

* `KnotContact.HasMorseChords K`: each chord of the conormal torus is nondegenerate.
* `KnotContact.HasMorseLinkChords K p`: so is each chord between the knot and the point.

## Main results

* `KnotContact.HasNondegenerateChords.hasMorseChords`, `KnotContact.HasMorseChords.nondegenerate`:
  the knots with nondegenerate chords are those where also no two chords begin at one point.
-/

open scoped RealInnerProductSpace

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

/-- Each chord of the unit conormal lift of the knot is a nondegenerate critical point of the
squared distance on pairs of points. -/
def HasMorseChords (K : SpaceKnot) : Prop :=
  ∀ c : ReebChord K, c.hessian.det ≠ 0

/-- The point is off the knot, and each chord of the unit conormal lift and each normal from the
point to the knot is a nondegenerate critical point of the squared distance. -/
structure HasMorseLinkChords (K : SpaceKnot) (p : Space) : Prop where
  /-- The point is off the knot. -/
  notMem : ∀ s, K 0 s ≠ p
  /-- The chords of the torus are nondegenerate. -/
  pure : HasMorseChords K
  /-- The critical points of the distance to the point are nondegenerate. -/
  mixed : ∀ s, ⟪K 0 s - p, deriv (K 0) s⟫ = 0 → footHessian K p (K 0 s) ≠ 0

/-- Nondegenerate chords are nondegenerate one by one. -/
theorem HasNondegenerateChords.hasMorseChords (h : HasNondegenerateChords K) :
    HasMorseChords K :=
  h.det_ne_zero

/-- Chords that are nondegenerate one by one are nondegenerate if no two begin at one point. -/
theorem HasMorseChords.nondegenerate (h : HasMorseChords K)
    (hi : Function.Injective (ReebChord.start : ReebChord K → Phase)) :
    HasNondegenerateChords K :=
  ⟨encard_le_two_iff_injective_start.2 hi, h⟩

/-- Nondegenerate chords of a link are nondegenerate one by one. -/
theorem HasNondegenerateLinkChords.hasMorseLinkChords (h : HasNondegenerateLinkChords K p) :
    HasMorseLinkChords K p :=
  ⟨h.notMem, h.pure, h.mixed⟩

/-- A link whose chords are nondegenerate one by one is in general position if each line of the flow
meets it in at most two points. -/
theorem HasMorseLinkChords.nondegenerate (h : HasMorseLinkChords K p)
    (hl : ∀ x, ((unitConormal K ∪ unitFibre p) ∩ Set.range fun τ => reebFlow τ x).encard ≤ 2) :
    HasNondegenerateLinkChords K p :=
  ⟨h.notMem, hl, h.pure, h.mixed⟩

/-- Then the conormal torus alone is in general position, too. -/
theorem HasNondegenerateLinkChords.hasNondegenerateChords (h : HasNondegenerateLinkChords K p) :
    HasNondegenerateChords K :=
  ⟨fun x => (Set.encard_le_encard (Set.inter_subset_inter_left _ Set.subset_union_left)).trans
    (h.encard_le_two x), h.pure⟩

end KnotContact
