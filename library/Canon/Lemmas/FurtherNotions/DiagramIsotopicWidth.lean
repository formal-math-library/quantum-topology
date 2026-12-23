/-
Isotopy of plane diagrams for tangles in boxes of different widths.
-/
import Canon.Lemmas.Tangle.WidenBox

/-!
# Plane diagrams of tangles in boxes of different widths

`TangleB.DiagramIsotopic` compares tangles in boxes of one width, while a plane diagram remembers
no width.  A tangle can be read in a wider box, with the same diagram, so any two tangles can be
compared in a common box.  Here that comparison is the isotopy of diagrams in which the width
plays no part at all.

## Main results

* `FurtherNotions.diagramIsotopic_widen_iff_exists`: two tangles read in a common box have isotopic
  diagrams exactly when a family of diagrams in a box of any width joins their images.
* `FurtherNotions.diagramIsotopic_iff_exists`: for tangles of one width the same holds as they are.
* `FurtherNotions.diagramIsotopic_widen_widen`: the same curves in boxes of two widths have isotopic
  diagrams in every common box.
-/

open TangleB

namespace FurtherNotions

variable {a c : ℕ} {T T' : TangleB a c}

/-- Two tangles of any widths, read in a box of width `w`, have isotopic plane diagrams exactly
when some smooth family of tangles in generic position with fixed end points, all in one box of the
right height and any width, joins their images.  The width `w` does not enter on the right. -/
theorem diagramIsotopic_widen_iff_exists {w : ℝ} (hw : T.width ≤ w) (hw' : T'.width ≤ w) :
    (T.widen w hw).DiagramIsotopic (T'.widen w hw') ↔ T.height = T'.height ∧
      ∃ F : ℝ → TangleB a c, IsSmoothFamily F ∧ HasFixedEnds F ∧
        (∀ s, (F s).HasGenericProjection) ∧ (F 0).height = T.height ∧
        (F 0).carrier = T.carrier ∧ (F 1).carrier = T'.carrier := by
  constructor
  · rintro ⟨-, hh, F, hF, hE, hgen, -, hh0, hc0, hc1⟩
    exact ⟨hh, F, hF, hE, hgen, hh0, hc0, hc1⟩
  · rintro ⟨hh, F, hF, hE, hgen, hh0, hc0, hc1⟩
    -- the family in a box that is wide enough for it and for the two tangles
    have hFw (s : ℝ) : (F s).width ≤ max w (F 0).width := (hF.1 s).trans_le (le_max_right _ _)
    exact (diagramIsotopic_widen_iff (T := T.widen w hw) (T' := T'.widen w hw') rfl
      (le_max_left w (F 0).width)).1 ⟨rfl, hh, fun s => (F s).widen _ (hFw s),
        ⟨fun _ => rfl, hF.2.1, hF.2.2.1, hF.2.2.2⟩, hE, hgen, rfl, hh0, hc0, hc1⟩

/-- Two tangles of one width have isotopic plane diagrams exactly when some smooth family of
tangles in generic position with fixed end points, in a box of any width, joins their images. -/
theorem diagramIsotopic_iff_exists (h : T.width = T'.width) :
    T.DiagramIsotopic T' ↔ T.height = T'.height ∧
      ∃ F : ℝ → TangleB a c, IsSmoothFamily F ∧ HasFixedEnds F ∧
        (∀ s, (F s).HasGenericProjection) ∧ (F 0).height = T.height ∧
        (F 0).carrier = T.carrier ∧ (F 1).carrier = T'.carrier :=
  (diagramIsotopic_widen_iff h le_rfl).symm.trans
    (diagramIsotopic_widen_iff_exists le_rfl h.ge)

/-- The same curves in generic position, kept in boxes of two widths `v` and `v'`, have isotopic
plane diagrams in every common box. -/
theorem diagramIsotopic_widen_widen (hT : T.HasGenericProjection) {v v' w : ℝ} (hv : T.width ≤ v)
    (hv' : T.width ≤ v') (hw : v ≤ w) (hw' : v' ≤ w) :
    ((T.widen v hv).widen w hw).DiagramIsotopic ((T.widen v' hv').widen w hw') :=
  (diagramIsotopic_widen_iff_exists (T := T.widen v hv) (T' := T.widen v' hv') hw hw').2
    ⟨rfl, fun _ => T, ⟨fun _ => rfl, fun _ => rfl, fun i => (T.arc_contDiff i).comp contDiff_snd,
      fun j => (T.circle_contDiff j).comp contDiff_snd⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ => hT, rfl,
      rfl, rfl⟩

end FurtherNotions
