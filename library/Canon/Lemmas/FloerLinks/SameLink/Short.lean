/-
Cuts that shorten the segments of crossings.
-/
import Canon.Lemmas.FloerLinks.SameLink.Cut

/-!
# Short crossing segments

The coarsest cuts that shorten crossing segments: every segment of a crossing is cut once before
and once after it, and no other segment is cut.

## Main definitions

* `FloerLinks.SameLink.IsShort`: such cuts.

This file contains helper definitions only.
-/

open Set GlFoam

noncomputable section

namespace FloerLinks.SameLink

/-- Segments in no crossing are not cut, and a segment of a crossing is cut once before and once
after it. -/
structure IsShort (D : DrawnDiagram) (S : Fin D.numEdges → Finset ℝ) : Prop extends
    IsCuts D S where
  /-- Plain segments are whole. -/
  plain : ∀ e, D.IsPlain e → S e = {0, 1}
  /-- The two cuts of an over segment. -/
  over : ∀ c, ∃ a b : ℝ, 0 < a ∧ a < overParam D c ∧ overParam D c < b ∧ b < 1 ∧
    S (D.overEdge c) = {0, a, b, 1}
  /-- The two cuts of an under segment. -/
  under : ∀ c, ∃ a b : ℝ, 0 < a ∧ a < underParam D c ∧ underParam D c < b ∧ b < 1 ∧
    S (D.underEdge c) = {0, a, b, 1}

end FloerLinks.SameLink
