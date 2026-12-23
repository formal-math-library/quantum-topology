/-
Lines of the Reeb flow that meet a conormal torus.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.KnotContact.ThreePoints

/-!
# Lines of the Reeb flow

A line of the Reeb flow that meets the unit conormal lift of a knot in three points gives two chords
that begin at one point, and conversely.

## Main results

* `KnotContact.encard_le_two_iff_injective_start`
* `KnotContact.HasNondegenerateChords.start_injective`
-/

namespace KnotContact

variable {K : SpaceKnot}

/-- The Reeb flow is a flow. -/
theorem reebFlow_reebFlow (a b : ℝ) (x : Phase) :
    reebFlow a (reebFlow b x) = reebFlow (a + b) x := by
  simp only [reebFlow, Prod.mk.injEq, and_true]
  module

/-- **Double points**: each line of the Reeb flow meets the unit conormal lift in at most two points
exactly if no two chords begin at one point. -/
theorem encard_le_two_iff_injective_start :
    (∀ x, (unitConormal K ∩ Set.range fun τ => reebFlow τ x).encard ≤ 2) ↔
      Function.Injective (ReebChord.start : ReebChord K → Phase) := by
  constructor
  · intro h c c' hcc
    by_contra hne
    have hl : c.length ≠ c'.length := fun e => hne (ReebChord.ext hcc e)
    obtain ⟨-, -, hn, -⟩ := id c.start_mem
    have hinj (a b : ℝ) (hab : reebFlow a c.start = reebFlow b c.start) : a = b := by
      have h0 : c.start.2 ≠ 0 := fun e => by simp [e] at hn
      exact smul_left_injective ℝ h0 (add_left_cancel (congrArg Prod.fst hab))
    have h0 : reebFlow 0 c.start = c.start := by simp [reebFlow]
    have h3 : ({reebFlow 0 c.start, reebFlow c.length c.start, reebFlow c'.length c.start} :
        Set Phase).encard = 3 := Set.encard_eq_three.2
      ⟨_, _, _, fun e => c.length_pos.ne (hinj _ _ e), fun e => c'.length_pos.ne (hinj _ _ e),
        fun e => hl (hinj _ _ e), rfl⟩
    refine absurd ((Set.encard_le_encard ?_).trans (h c.start)) (by rw [h3]; decide)
    rintro _ (rfl | rfl | rfl)
    · exact ⟨h0.symm ▸ c.start_mem, 0, rfl⟩
    · exact ⟨c.finish_mem, _, rfl⟩
    · exact ⟨hcc ▸ c'.finish_mem, _, rfl⟩
  · refine fun h x => encard_inter_range_le_two fun {u v w} hu hv hw huv huw => ?_
    have h1 := congrArg ReebChord.length (@h
      ⟨_, v - u, sub_pos.2 huv, hu, by rwa [reebFlow_reebFlow, sub_add_cancel]⟩
      ⟨_, w - u, sub_pos.2 huw, hu, by rwa [reebFlow_reebFlow, sub_add_cancel]⟩ rfl)
    simp only at h1
    linarith

/-- In general position no two chords begin at one point. -/
theorem HasNondegenerateChords.start_injective (h : HasNondegenerateChords K) :
    Function.Injective (ReebChord.start : ReebChord K → Phase) :=
  encard_le_two_iff_injective_start.1 h.encard_le_two

end KnotContact
