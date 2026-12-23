/-
The rank of the cables of the kinked circle in homological degree zero.
-/
import Canon.Lemmas.Khovanov.CableBound.Bound

/-!
# The word of the cable of the kinked circle

The cable on `n` strands of a circle with one curl is a full twist closed up, with one curl on
every strand.  The recursion that bounds six full twists in the cable of the five-crossing diagram
bounds one full twist closed up by the same degrees, moved down by `30 r + 11` on `2 r + 1`
strands.

## Main definitions and results

* `KhovanovB.PlatWord.circleWord`: the cable of the kinked circle.
* `KhovanovB.PlatWord.rank_circleWord_le`: the bound.
-/

namespace KhovanovB

open PermCube

namespace PlatWord

/-- A word on `n` strands closed up by `n` nested pairs on its right. -/
def closeRight (n : ℕ) (w : List Piece) : List Piece := peaks 0 n ++ w ++ valleys 0 n

/-- **The cable of the kinked circle.** -/
def circleWord (n : ℕ) : List Piece := closeRight n (kinkCable n)

/-- A maximum slides once round a closed word. -/
theorem same_closeRight {n j : ℕ} {w : List Piece} (hj : j + 2 ≤ n) (hw : Fits n w (n - 2)) :
    Same (closeRight n (w ++ [.peak j])) (closeRight (n - 2) ([Piece.peak j] ++ w)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel] at hw ⊢
  have z1 : Same ([Piece.peak j] ++ valleys 0 (m + 2))
      ([Piece.valley (2 * m - j)] ++ valleys 0 m) :=
    same_peak_valleys_left (Nat.zero_le j) (by omega) rfl (by omega)
  have z2 : Same (peaks 0 (m + 2) ++ [.valley (2 * m + 2 - j)]) (peaks 0 m ++ [.peak j]) :=
    same_peaks_valley_right (by omega) (by omega) rfl (by omega)
  have z3 : Same (w ++ [Piece.valley (2 * m - j)]) ([Piece.valley (2 * m + 2 - j)] ++ w) :=
    hw.rise (by omega) (by omega)
  refine (z1.mid (peaks 0 (m + 2) ++ w) [] (by simp [closeRight]) rfl).trans ?_
  refine (z3.mid (peaks 0 (m + 2)) (valleys 0 m) (by simp) rfl).trans ?_
  exact z2.mid [] (w ++ valleys 0 m) (by simp) (by simp [closeRight])

/-- A full twist but the last crossings of the last row, closed up. -/
def circleTwist (n i : ℕ) : List Piece := closeRight n (times (n - 1) (twist n) ++ row 0 i)

theorem circleTwist_top (m : ℕ) :
    circleTwist (m + 1) m = closeRight (m + 1) (times (m + 1) (twist (m + 1))) := by
  rw [times_succ']
  rfl

/-- A full twist but one row, closed up, above a degree. -/
theorem vanishes_circleTwist (m : ℕ) : Vanishes (circleTwist (m + 1) 0) (m : ℤ) := by
  have h := vanishes_partTwist m (peaks 0 (m + 1)) (valleys 0 (m + 1)) (m : ℤ)
    fun U V k hU hU' hV hV' => by
      refine (vanishes_crossings _).mono ?_
      rw [crossings_eq_zero fun x hx => ?_]
      · push_cast
        nlinarith
      · simp only [List.mem_append, peaks, valleys, List.mem_map] at hx
        rcases hx with ((⟨a, -, rfl⟩ | hx) | hx) | ⟨a, -, rfl⟩
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr (hU' x hx)
        · exact hV' x hx
        · exact Or.inr ⟨_, rfl⟩
  simpa [circleTwist, closeRight] using h

/-- **The rank of a full twist but some crossings, closed up, in its highest degree.** -/
theorem rankLE_circleTwist : ∀ r i : ℕ, i ≤ 2 * r →
    RankLE (circleTwist (2 * r + 1) i) (4 * r - i)
      fun k => (degrees r i).count (k + (30 * r + 11))
  | 0, i, hi => by
    obtain rfl : i = 0 := by omega
    intro n C hC k
    have h : RankLE (circleTwist (2 * 0 + 1) 0) 0 fun k =>
        (if k - 2 = 0 then 1 else 0) + if k + 2 = 0 then 1 else 0 :=
      RankLE.of_circle (u := []) (v := []) (i := 0) (by rfl) fun n C hC k =>
        (rank_nil_le hC 0 k).trans (le_of_eq (if_congr (and_iff_right rfl) rfl rfl))
    refine (h n C (by simpa using hC) k).trans (le_of_eq ?_)
    simp only [degrees, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton,
      Nat.cast_zero, mul_zero, zero_add]
    rw [add_comm (if k + 11 = 9 then 1 else 0)]
    congr 1 <;> refine if_congr (by omega) rfl rfl
  | r + 1, 0, _ => fun n C hC k => by
    rw [vanishes_circleTwist (2 * (r + 1)) n C hC _ k (by push_cast; omega)]
    exact Nat.zero_le _
  | r + 1, i + 1, hi => by
    have h₀ := rankLE_circleTwist (r + 1) i (by omega)
    have e₀ : 4 * ((r + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) + 1 =
        4 * ((r + 1 : ℕ) : ℤ) - (i : ℤ) := by
      push_cast
      ring
    refine RankLE.of_resolution (i := i)
      (u := peaks 0 (2 * (r + 1) + 1) ++
        times (2 * (r + 1) + 1 - 1) (twist (2 * (r + 1) + 1)) ++ row 0 i)
      (v := valleys 0 (2 * (r + 1) + 1))
      (b₁ := if i ≤ 2 * r then fun k => (degrees r i).count (k - 6 + (30 * r + 11))
        else fun k => (degrees r (2 * r)).count (k - 5 + (30 * r + 11)) +
          (degrees r (2 * r)).count (k - 1 + (30 * r + 11)))
      (by simp [circleTwist, closeRight, row_succ, List.append_assoc])
      (b₀ := fun k => (degrees (r + 1) i).count (k + (30 * ((r + 1 : ℕ) : ℤ) + 11)))
      ?_ ?_ ?_
    · intro k
      conv_rhs => rw [degrees]
      rw [Multiset.count_add, count_map_sub]
      refine add_le_add (le_of_eq (congrArg (fun z => (degrees (r + 1) i).count z)
        (by push_cast; ring))) (le_of_eq ?_)
      by_cases h : i ≤ 2 * r
      · rw [if_pos h, if_pos h, count_map_add]
        exact congrArg (fun z => (degrees r i).count z) (by push_cast; ring)
      · rw [if_neg h, if_neg h, Multiset.count_add, count_map_add, count_map_add]
        exact congrArg₂ (· + ·) (congrArg (fun z => (degrees r (2 * r)).count z)
          (by push_cast; ring)) (congrArg (fun z => (degrees r (2 * r)).count z)
          (by push_cast; ring))
    · rw [e₀]
      simpa [circleTwist, closeRight, List.append_assoc] using h₀
    · -- the smoothing on two strands fewer
      set n := 2 * (r + 1) + 1 with hn
      have hw : Fits n (times (n - 1) (twist n) ++ row 0 i ++ [Piece.valley i]) (n - 2) :=
        (((fits_twist n).times _).append (fits_row (by omega))).append
          (Fits.valley_iff.2 ⟨by omega, by omega⟩)
      refine (same_closeRight (j := i) (by omega) hw).rankLE [] []
        (by simp [closeRight, List.append_assoc]) ?_
      by_cases h : i ≤ 2 * r
      · rw [if_pos h]
        refine (moves_peak_partTwist (n := n) (i := i) (by omega)).rankLE (peaks 0 (n - 2))
          (row 0 i ++ [.valley i] ++ valleys 0 (n - 2)) (by simp [closeRight, List.append_assoc])
          (fun k => (degrees r i).count (k + (30 * r + 11))) (fun k => le_of_eq ?_) ?_
        · exact congrArg (fun z => (degrees r i).count z) (by ring)
        refine (same_peak_row_left (i := i + 1) (p := 0) (m := i) (by omega)).rankLE
          (peaks 0 (n - 2) ++ times (n - 2 - 1) (twist (n - 2)))
          ([.valley i] ++ valleys 0 (n - 2)) (by simp) ?_
        refine (same_zigzag_right i).rankLE
          (peaks 0 (n - 2) ++ times (n - 2 - 1) (twist (n - 2)) ++ row 0 i) (valleys 0 (n - 2))
          (by simp) ?_
        have h₁ := rankLE_circleTwist r i h
        rw [show n - 2 = 2 * r + 1 by omega, show (4 : ℤ) * ((r + 1 : ℕ) : ℤ) -
          ((i + 1 : ℕ) : ℤ) - 1 + (-2, -6).1 = 4 * (r : ℤ) - i by push_cast; ring]
        simpa [circleTwist, closeRight, List.append_assoc] using h₁
      · obtain rfl : i = 2 * r + 1 := by omega
        rw [if_neg h]
        have e := moves_peak_partTwist_top (n := n) (by omega)
        rw [show n - 2 = 2 * r + 1 by omega] at e ⊢
        refine e.rankLE (peaks 0 (2 * r + 1)) (valleys 0 (2 * r + 1))
          (by simp [closeRight, List.append_assoc])
          (fun k => (degrees r (2 * r)).count (k - 2 + (30 * r + 11)) +
            (degrees r (2 * r)).count (k + 2 + (30 * r + 11))) (fun k => le_of_eq ?_) ?_
        · exact congrArg₂ (· + ·) (congrArg (fun z => (degrees r (2 * r)).count z) (by ring))
            (congrArg (fun z => (degrees r (2 * r)).count z) (by ring))
        have h₁ := rankLE_circleTwist r (2 * r) le_rfl
        rw [circleTwist_top] at h₁
        refine RankLE.of_circle (u := peaks 0 (2 * r + 1) ++ times (2 * r + 1) (twist (2 * r + 1)))
          (v := valleys 0 (2 * r + 1)) (i := 2 * r + 1) (by simp)
          (b := fun k => (degrees r (2 * r)).count (k + (30 * r + 11))) ?_
        rw [show (4 : ℤ) * ((r + 1 : ℕ) : ℤ) - ((2 * r + 1 + 1 : ℕ) : ℤ) - 1 + (-1, -3).1 =
          4 * (r : ℤ) - ((2 * r : ℕ) : ℤ) by push_cast; ring]
        simpa [closeRight, List.append_assoc] using h₁

/-- **The bound for the cable of the kinked circle.**  A cube drawn by it on `2 r + 1` strands has
in the degree `-1` and the quantum degree `2 j - 3` at most as many dimensions as
`2 j + 36 r + 11` occurs among the degrees. -/
theorem rank_circleWord_le (r : ℕ) {N : ℕ} {C : PermCube N}
    (hC : C.Draws (circleWord (2 * r + 1))) (j : ℤ) :
    C.rank (-1) (2 * j - 3) ≤ (degrees r (2 * r)).count (2 * j + (36 * r + 11)) := by
  obtain ⟨N', C', hC', e⟩ := moves_kinkCable (n := 2 * r + 1) (by omega)
    (peaks 0 (2 * r + 1)) (valleys 0 (2 * r + 1)) N C
    (by simpa [circleWord, closeRight] using hC)
  rw [e]
  convert rankLE_circleTwist r (2 * r) le_rfl N' C'
    (by rw [circleTwist_top]; simpa [closeRight] using hC')
    (2 * j - 3 + 3 * ((2 * r + 1 : ℕ) : ℤ)) using 2 <;> push_cast <;> ring

end PlatWord

end KhovanovB
