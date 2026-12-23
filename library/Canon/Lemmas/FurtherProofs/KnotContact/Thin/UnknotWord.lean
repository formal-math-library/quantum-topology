/-
The word with each generator once and the thin knot on one strand are unknots.
-/
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Closure
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.WordBlocks

/-!
# Thin unknots

The word with each generator once arises from the empty word on one strand by stabilisations, so
it closes up to an unknot.  So does a thin knot on one strand: its strand contracts to the constant
one.

## Main results

* `KnotContact.Thin.isClosure_unknotWord`: the word with each generator once closes up to an unknot.
* `KnotContact.Thin.IsKnot.isotopicB_unknot`: a thin knot on one strand is an unknot.
-/

noncomputable section

open Braid

namespace KnotContact.Thin

/-- The word with each generator once closes up to an unknot. -/
theorem isClosure_unknotWord {n : ℕ} (hn : 0 < n) :
    IsClosure (BraidGroup.mk n (FreeGroup.mk (unknotWord n))) Knot.unknot := by
  induction n, hn using Nat.le_induction with
  | base => exact ClosedBraid.isClosure_one_unknot
  | succ n hn ih =>
    have h := ih.stabilise ⟨n - 1, by omega⟩ (by simp; omega) true
    rw [← BraidGroup.mk_map_liftLetter_append] at h
    convert h using 3
    refine List.ext_getElem (by simp [unknotWord]; omega) fun i h1 h2 => ?_
    have h3 : i < n := by simpa [unknotWord] using h1
    rcases Nat.lt_or_ge i (n - 1) with h4 | h4
    · rw [List.getElem_append_left (by simpa [unknotWord] using h4)]
      simp [unknotWord, liftLetter]
    · rw [List.getElem_append_right (by simpa [unknotWord] using h4)]
      simp [unknotWord]
      omega

/-- A thin knot on one strand is isotopic to the plane circle. -/
theorem IsKnot.isotopicB_unknot {r z : Fin 1 → ℝ → ℝ} {ε : ℝ} {K : SpaceKnot} (hK : IsKnot r z ε K)
    (h : IsConfLoop 1 r z) (hε : 0 < ε) : K.IsotopicB Knot.unknot := by
  have h1 : ConfHomotopic 1 r z (fun _ _ => 1) fun _ _ => 0 :=
    .of_pattern h (fun _ => contDiff_const) (fun _ => contDiff_const) (fun _ _ => one_pos)
      (fun _ _ => rfl) (fun _ _ => rfl) fun _ a b hab => (hab (Subsingleton.elim a b)).elim
  refine hK.isotopicB h1.symm (fun i j => Subsingleton.elim i j ▸ .rfl) hε ⟨0, fun t => ?_⟩
  show Knot.unknotCurve t = _
  ext i
  fin_cases i <;> simp [Knot.unknotCurve, ClosedBraid.cyl]

end KnotContact.Thin
