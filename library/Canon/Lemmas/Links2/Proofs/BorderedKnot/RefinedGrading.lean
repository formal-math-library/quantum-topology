import Canon.Lemmas.BorderedKnot.Duality.DD.LocalDegrees
import Canon.Lemmas.BorderedKnot.Duality.DD.Window
import Canon.Published2.BorderedKnot.RefinedGrading

/-!
# The refined grading of a word of crossings in a window

The computations about words of crossings read the refined grading of a list of corners, times four,
at a point of the line below the word.  It is the refined grading, with the opposite sign at upward
points.

## Main result

* `Published2.Links.BorderedKnot.gradeBelow_eq`
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot DDWindow Published2.BorderedKnot

/-- **The refined gradings agree.** Let `st` be a word of crossings below a line with `w` points,
from the bottom up, `up` the upward points of this line and `qs` the corners of the crossings.  The
value of the proofs at a point of the line below the word is the coordinate of the refined grading,
negated when the point is upward. -/
theorem gradeBelow_eq {w : ℕ} (up : List Bool) {st : List Cross}
    (hst : ∀ x ∈ st, 1 ≤ x.2 ∧ x.2 + 1 ≤ w) (qs : List Corner) {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ w) :
    gradeBelow w up st qs t = pointSign (upBelowAll w st up) t *
      refinedGrading (List.zipWith (fun x q => (x.2, x.1, q)) st qs).reverse t := by
  induction st generalizing qs t h1 h2 with
  | nil => simp [gradeBelow, refinedGrading]
  | cons x st ih =>
    cases qs with
    | nil => simp [gradeBelow, refinedGrading]
    | cons q qs =>
      have hx := hst x List.mem_cons_self
      have ht : swapAt x.2 t = Equiv.swap x.2 (x.2 + 1) t := by
        simp [swapAt, Equiv.swap_apply_def]
      have hb : 1 ≤ swapAt x.2 t ∧ swapAt x.2 t ≤ w := by
        simp only [swapAt]
        split_ifs <;> omega
      have hs : pointSign (upBelowAll w (x :: st) up) t =
          pointSign (upBelowAll w st up) (swapAt x.2 t) := by
        rw [pointSign, upBelowAll, upBelow, genAt_map_range _ h1 h2, Nat.sub_add_cancel h1,
          pointSign]
      have hc : cornerGrade (upBelowAll w (x :: st) up) x.2 t q =
          pointSign (upBelowAll w (x :: st) up) t *
            if t = x.2 then q.grading.1 else if t = x.2 + 1 then q.grading.2 else 0 := by
        rw [cornerGrade]
        split_ifs with h h' <;> simp [*]
      have hg : gradeBelow w up (x :: st) (q :: qs) t =
          kindSign x.1 * cornerGrade (upBelowAll w (x :: st) up) x.2 t q +
            gradeBelow w up st qs (swapAt x.2 t) := rfl
      rw [hg, ih (fun y hy => hst y (List.mem_cons_of_mem _ hy)) qs hb.1 hb.2, hc, ← hs,
        List.zipWith_cons_cons, List.reverse_cons, refinedGrading, refinedGrading,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ht, kindSign]
      ring

end Published2.Links.BorderedKnot
