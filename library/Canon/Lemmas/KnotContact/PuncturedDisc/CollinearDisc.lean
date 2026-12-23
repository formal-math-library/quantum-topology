/-
Discs with two and with three negative punctures over chords made up of others.
-/
import Canon.Lemmas.KnotContact.PuncturedDisc.ChainDisc
import Canon.Lemmas.KnotContact.PuncturedDisc.CollinearKnot

/-!
# Discs over the chords between collinear points

The chords of `KnotContact.RigidDiscs.collinearKnot` between its collinear points are made up of
shorter ones, so there are discs over them with these at the negative punctures.

## Main definition

* `KnotContact.RigidDiscs.collinearDisc`: the disc with two negative punctures, for every
  cylindrical structure.
-/

noncomputable section

namespace KnotContact.RigidDiscs

/-- The chord between the last three points is made up of its halves. -/
theorem isChain_wholeChord : IsChain wholeChord ![farChord, nearChord] := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [← Finset.filter_lt_eq_Ioi, Finset.sum_filter, Fin.sum_univ_two]
    fin_cases i <;> refine Prod.ext ?_ rfl <;> ext j <;> fin_cases j <;>
      simp [farChord, nearChord, wholeChord, reebFlow]
  · norm_num [farChord, nearChord, wholeChord]

/-- The chord between the first point and the last is made up of three others. -/
theorem isChain_fullChord : IsChain fullChord ![farChord, nearChord, outerChord] := by
  have h (i : Fin 3) : ∑ j ∈ Finset.Ioi i, (![farChord, nearChord, outerChord] j).length =
      ![12, 10, 0] i := by
    rw [← Finset.filter_lt_eq_Ioi, Finset.sum_filter, Fin.sum_univ_three]
    fin_cases i <;> simp [farChord, nearChord, outerChord]
    norm_num
  refine ⟨fun i => ?_, ?_⟩
  · rw [h]
    fin_cases i <;> refine Prod.ext ?_ rfl <;> ext j <;> fin_cases j <;>
      norm_num [farChord, nearChord, outerChord, fullChord, reebFlow]
  · rw [Fin.sum_univ_three]
    show (2 : ℝ) + 2 + 10 = 14
    norm_num

variable {J : Phase → Phase →L[ℝ] Phase}

/-- The disc with a positive puncture at the whole chord and negative ones at its halves. -/
def collinearDisc (hJ : IsCylindrical J) : ConeDisc collinearKnot J :=
  chainDisc hJ isChain_wholeChord (x := ![0, 1]) (by simp [Fin.strictMono_iff_lt_succ]) 0

theorem isRigid_collinearDisc (hJ : IsCylindrical J) : (collinearDisc hJ).IsRigid := by
  show wholeChord.degree = ∑ i, (![farChord, nearChord] i).degree + 1
  simp [degree_wholeChord, degree_farChord, degree_nearChord]

end KnotContact.RigidDiscs

end
