/-
The signed count of the strands to the left is minus the winding number.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Topology.SlabWord
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Glue
import Canon.Published2.BorderedKnot.WindingNumber

/-!
# Winding numbers of sliced knot diagrams

The proofs about the regions of an oriented knot diagram count the strands to the left of an
interval of a line, those that run upwards with the sign `+1` and those that run downwards with the
sign `-1`.  This is the winding number of the diagram about the points of the interval, with the
other sign.

## Main results

* `Published2.Links.BorderedKnot.winding_eq`: the signed count is minus the winding number.
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot _root_.BorderedKnot.MarkedSlicedDiagram Diagram Published2.BorderedKnot

/-- The sum of the signs of the first entries of a list is the number of those that are true minus
the number of those that are false. -/
theorem sum_signQ_eq (l : List Bool) {t : ℕ} (ht : t ≤ l.length) :
    ∑ i ∈ Finset.range t, signQ (l.getD i false) =
      ((l.take t).count true : ℚ) - (l.take t).count false := by
  induction l generalizing t with
  | nil => simp_all
  | cons b l ih =>
    cases t with
    | zero => simp
    | succ t =>
      rw [Finset.sum_range_succ', List.take_succ_cons]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [ih (by simpa using ht)]
      cases b <;> simp [signQ] <;> ring

/-- At every interval of every line of an oriented knot diagram the signed count of the proofs, in
which strands that run upwards count positively, is minus the winding number. -/
theorem winding_eq (D : MarkedSlicedDiagram) (p : D.LineInterval) :
    D.winding p.1 = -(windingNumber D p.1.1 p.1.2 : ℚ) := by
  obtain ⟨⟨j, t⟩, hj, ht⟩ := p
  dsimp only at hj ht ⊢
  have hlen : t ≤ (D.dir.getD j []).length := by
    rcases hj.lt_or_eq with hj | rfl
    · rwa [(length_of_orientedRow (StateSum.IsOrientation.orientedRow_layer D.oriented hj)).1]
    · have h0 : Sliced.layer D.word D.word.length = [] := by simp [Sliced.layer]
      rw [h0] at ht
      exact (Nat.le_zero.1 ht).le.trans (Nat.zero_le _)
  change ∑ i ∈ Finset.range t, signQ ((D.dir.getD j []).getD i false) = _
  rw [sum_signQ_eq _ hlen, windingNumber]
  push_cast
  ring

end Published2.Links.BorderedKnot
