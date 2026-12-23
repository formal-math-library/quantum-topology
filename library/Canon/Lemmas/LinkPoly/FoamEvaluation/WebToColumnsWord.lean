/-
The words of a column run.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ColumnWord
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumns
import Mathlib.Tactic.Linarith

/-!
# The words of a column run

A run changes true and upward heights at the same places, so it gives two words of the same
length.  That of the upward heights runs through states; the true heights and the upward ones
stay congruent modulo `N`.  At a sorted start no column can be lowered.

## Main results

* `GlFoam.ColumnRun.exists_words`: the two words of a run.
* `GlFoam.ColumnWord.not_isState_step_sorted`: no column of a sorted state can be lowered.
-/

namespace GlFoam

open Function

namespace ColumnWord

/-- A change of one column to a given height. -/
theorem step_eq_update (U : ℤ → ℤ) (b u : ℤ) : step U (b, u - U b) = update U b u := by
  funext c
  rcases eq_or_ne c b with rfl | h
  · simp [step]
  · simp [step, h]

/-- At a sorted state no column can be lowered. -/
theorem not_isState_step_sorted (N : ℕ) (a c : ℤ) :
    ¬ IsState N (step (fun k => (N : ℤ) * max 0 (a - k)) (c, -1)) := by
  intro h
  rcases le_or_gt a c with hc | hc
  · have := (h c).1
    simp [step, max_eq_left (show a - c ≤ 0 by omega),
      max_eq_left (show a - (c + 1) ≤ 0 by omega)] at this
  · have := (h (c - 1)).2
    simp [step, max_eq_right (show 0 ≤ a - c by omega),
      max_eq_right (show 0 ≤ a - (c - 1) by omega)] at this
    linarith

end ColumnWord

/-- The upward heights of a column state form a state of a column word. -/
theorem IsColumnState.isState {N : ℕ} {U T : ℤ → ℤ} (h : IsColumnState N U T) :
    ColumnWord.IsState N U := fun k => by
  have := h.antitone k
  have := h.fall k
  omega

/-- The list of changes of a run as a word of the upward heights. -/
def upperWord : (ℤ → ℤ) → List (ℤ × ℤ × ℤ) → List (ℤ × ℤ)
  | _, [] => []
  | U, (b, _, u) :: ops => (b, u - U b) :: upperWord (update U b u) ops

/-- The list of changes of a run as a word of the true heights. -/
def trueWord : (ℤ → ℤ) → List (ℤ × ℤ × ℤ) → List (ℤ × ℤ)
  | _, [] => []
  | T, (b, t, _) :: ops => (b, t - T b) :: trueWord (update T b t) ops

/-- Both words of a run go from its start to its end with the same columns, that of the upward
heights through states, and on the way the heights stay congruent modulo `N`. -/
theorem ColumnRun.exists_words {N : ℕ} {U T U' T' : ℤ → ℤ} {ops : List (ℤ × ℤ × ℤ)}
    {es : List SliceEvent} (h : ColumnRun N U T ops U' T' es) :
    ColumnWord.IsWord N U (upperWord U ops) ∧ ColumnWord.endState U (upperWord U ops) = U' ∧
      ColumnWord.endState T (trueWord T ops) = T' ∧
        (upperWord U ops).map Prod.fst = (trueWord T ops).map Prod.fst ∧
          ∀ n, IsColumnState N (ColumnWord.endState U ((upperWord U ops).take n))
            (ColumnWord.endState T ((trueWord T ops).take n)) := by
  induction h with
  | nil h => exact ⟨trivial, rfl, rfl, rfl, fun n => by
      simpa [upperWord, trueWord, ColumnWord.endState] using h⟩
  | @cons U T U' T' b t u ops es h hc hrun ih =>
    obtain ⟨hw, hU, hT, hfst, hn⟩ := ih
    have hnext : IsColumnState N (update U b u) (update T b t) := by
      simpa [ColumnWord.endState] using hn 0
    refine ⟨?_, ?_, ?_, ?_, fun n => ?_⟩
    · exact ⟨ColumnWord.step_eq_update U b u ▸ hnext.isState,
        (ColumnWord.step_eq_update U b u).symm ▸ hw⟩
    · rw [upperWord, ColumnWord.endState_cons, ColumnWord.step_eq_update, hU]
    · rw [trueWord, ColumnWord.endState_cons, ColumnWord.step_eq_update, hT]
    · simp [upperWord, trueWord, hfst]
    · cases n with
      | zero => simpa [ColumnWord.endState] using h
      | succ n =>
        simpa [upperWord, trueWord, ColumnWord.endState_cons, ColumnWord.step_eq_update] using hn n

end GlFoam
