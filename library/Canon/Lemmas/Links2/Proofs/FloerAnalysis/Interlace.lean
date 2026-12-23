/-
Interlaced crossings of the proofs and the official ones.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Rigidity.Axioms
import Canon.Lemmas.Links2.Proofs.Diagram.LandoGraph

/-!
# Interlaced crossings

In the proofs two crossings interlace at a state when a change of the smoothing at the first one
separates the circles at the second one.  This is meant for states with one circle.  Officially the
chords of two crossings are interlaced when a trip around a circle of the state comes past them in
alternation.

## Main statements

* `Published2.Links.FloerAnalysis.interlaced_iff`: for all states, the crossings that are officially
  interlaced are those of the proofs for which the second one meets only one circle.
* `Published2.Links.FloerAnalysis.interlace_iff`: the two notions agree for the states with one
  circle.
-/

open Diagram Diagram.PD FloerAnalysis.Rigidity

namespace Published2.Links.FloerAnalysis

/-- The smoothing arcs of an interlaced crossing lie on one circle. -/
theorem isSelfMeet_of_interlaced {D : PD} {s : D.State} {a b : D.Crossing}
    (h : Published2.LandoGraph.Interlaced D s a b) : a ≠ b ∧ D.IsSelfMeet s a := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  obtain ⟨d, i, j, k, hi, hij, hjk, hk, rfl, hbi, hj, -⟩ := h
  have hjN := hjk.trans hk
  have h0 := LandoGraph.iterate_eq_opp h1 h2 s (hi.trans hij) hjN hj
  refine ⟨fun hab => hij.ne ?_, (D.dartCircle_opp_iff_zero s d.1 d.2).1
    ((LandoGraph.dartCircle_eq_iff_iterate h1 h2 s (D.checkerboard_opp h1 h2 d).symm).2
      ⟨j, hjN, h0⟩)⟩
  exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (hij.trans hjN) hjN).1
    ((LandoGraph.iterate_eq_opp h1 h2 s hi (hij.trans hjN) (hbi.trans hab.symm)).trans h0.symm)

/-- **Interlaced crossings.**  Two crossings are officially interlaced at a state if and only if the
second one meets only one circle and they interlace in the sense of the proofs. -/
theorem interlaced_iff (D : PD) (s : D.State) (a b : D.Crossing) :
    Published2.LandoGraph.Interlaced D s a b ↔ D.IsSelfMeet s b ∧ Interlace s a b := by
  refine ⟨fun h => ⟨(isSelfMeet_of_interlaced h.symm).2, (isSelfMeet_of_interlaced h).1,
    LandoGraph.not_isSelfMeet_toggle_of_interlaced h⟩, fun ⟨hb, hab, hn⟩ =>
      LandoGraph.interlaced_of_interlaceOn ⟨hab, ?_, hb, hn⟩⟩
  by_contra ha
  exact hn ((dartCircle_toggle_eq_iff ha _ _).2 (Or.inl hb))

/-- **Interlaced crossings at a state with one circle.**  There the crossings that interlace in the
sense of the proofs are those that are officially interlaced. -/
theorem interlace_iff {D : PD} {s : D.State} (hs : circles s = 1) (a b : D.Crossing) :
    Interlace s a b ↔ Published2.LandoGraph.Interlaced D s a b := by
  rw [interlaced_iff]
  exact (and_iff_right (Fintype.card_le_one_iff.1 hs.le _ _)).symm

end Published2.Links.FloerAnalysis
