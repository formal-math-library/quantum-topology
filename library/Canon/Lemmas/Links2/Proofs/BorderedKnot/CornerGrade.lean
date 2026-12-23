import Canon.Lemmas.BorderedKnot.Duality.DD.LocalDegrees
import Canon.Lemmas.BorderedKnot.Duality.DD.Window

/-!
# The refined grading of a corner in a window

The computations about words of crossings read the refined grading of a corner, times four, at one
point of the line below the crossing, with the sign of the orientation.  At the two positions of the
crossing these are the coordinates of `BorderedKnot.Corner.grading`, with the opposite sign at
upward points, and elsewhere they vanish.  Their sum is four times the Alexander grading of the
corner.

## Main results

* `Published2.Links.BorderedKnot.cornerGrade_eq`: the values.
* `Published2.Links.BorderedKnot.sum_cornerGrade`: their sum.
-/

namespace Published2.Links.BorderedKnot

open _root_.BorderedKnot DDWindow

variable {m i : ℕ} (hi : 1 ≤ i) (him : i + 1 ≤ m) (S : Finset ℕ) (q : Corner)
include hi him

/-- For a crossing of the strands `i` and `i + 1` above a line with `m` points and the set `S` of
upward points, the proofs use the two coordinates of the refined grading at the points `i` and
`i + 1`, negated at upward points, and zero at all other points. -/
theorem cornerGrade_eq (t : ℕ) :
    cornerGrade (upAt 0 m S) i t q = (if t ∈ S then -1 else 1) *
      if t = i then q.grading.1 else if t = i + 1 then q.grading.2 else 0 := by
  have h : ∀ t, 1 ≤ t → t ≤ m → pointSign (upAt 0 m S) t = if t ∈ S then -1 else 1 :=
    fun t h1 h2 => by simp [pointSign, genAt_upAt h1 h2]
  rw [cornerGrade, h i hi (by omega), h (i + 1) (by omega) him]
  by_cases h1 : t = i
  · simp [h1]
  · by_cases h2 : t = i + 1 <;> simp [h1, h2]

/-- The sum of the values over the line is four times the Alexander grading of the corner. -/
theorem sum_cornerGrade :
    ∑ t ∈ Finset.Icc 1 m, (cornerGrade (upAt 0 m S) i t q : ℚ) = 4 * q.alexander S i := by
  rw [Finset.sum_eq_add_of_mem i (i + 1) (Finset.mem_Icc.2 ⟨hi, by omega⟩)
    (Finset.mem_Icc.2 ⟨by omega, him⟩) (by omega) fun t _ ht => by
      rw [cornerGrade_eq hi him]
      simp [ht.1, ht.2], cornerGrade_eq hi him, cornerGrade_eq hi him, Corner.alexander]
  by_cases h1 : i ∈ S <;> by_cases h2 : i + 1 ∈ S <;> simp [h1, h2] <;> ring

end Published2.Links.BorderedKnot
