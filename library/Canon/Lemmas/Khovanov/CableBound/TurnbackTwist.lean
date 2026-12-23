/-
The highest homological degree of full twists.
-/
import Canon.Lemmas.Khovanov.CableBound.Vanishing

/-!
# Full twists above a degree

Maxima below a full twist move above it and leave the twist of the strands that are left.
Smoothing the crossings of that twist bounds the highest degree of a full twist by those of the
minima followed by maxima that may replace it.

## Main results

* `KhovanovB.PlatWord.vanishes_fullTwist`: a full twist.
* `KhovanovB.PlatWord.vanishes_partTwist`: a full twist without one of its rows.
-/

namespace KhovanovB

namespace PlatWord

/-- A maximum passes a row from the right to the left and moves one place to the right. -/
theorem same_peak_revRow {j m : ℕ} (h : j ≤ m) :
    Same ([Piece.peak j] ++ (row 0 (m + 2)).reverse)
      ((row 0 m).reverse ++ [.peak (j + 1)]) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show j + b + 2 = j + 2 + b by omega, row_add 0 (j + 2) b, row_succ, row_succ,
    row_add 0 j b, List.reverse_append, List.reverse_append, List.reverse_append,
    List.reverse_append]
  simp only [Nat.zero_add, List.reverse_cons, List.reverse_nil, List.nil_append]
  have h1 : Same ([Piece.peak j] ++ (row (j + 2) b).reverse)
      ((row j b).reverse ++ [.peak j]) := by
    have e := same_past (x := Piece.peak j) (Piece.lower 2) (w := (row (j + 2) b).reverse)
      fun x hx => by
        obtain ⟨c, hc, -, rfl⟩ := mem_row.1 (List.mem_reverse.1 hx)
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hc
        rw [Piece.lower, show j + 2 + t - 2 = j + t by omega,
          show j + 2 + t = j + t + 2 by omega]
        exact same_peak_cross_right (by omega) true
    rwa [List.map_reverse, map_lower_row (by omega), Nat.add_sub_cancel] at e
  have h2 : Same [Piece.peak j, σ (j + 1), σ j] [.peak (j + 1)] :=
    ((same_turn_peak' j true).mid [] [σ j] rfl rfl).trans
      (by simpa [σ] using (same_bigon j false).left [.peak (j + 1)])
  have h3 : Same ([Piece.peak (j + 1)] ++ (row 0 j).reverse)
      ((row 0 j).reverse ++ [.peak (j + 1)]) := by
    simpa using same_past (x := Piece.peak (j + 1)) id (w := (row 0 j).reverse) fun x hx => by
      obtain ⟨c, -, hc, rfl⟩ := mem_row.1 (List.mem_reverse.1 hx)
      exact same_peak_cross_left (by omega) true
  refine (h1.mid [] ([σ (j + 1)] ++ [σ j] ++ (row 0 j).reverse) (by simp) rfl).trans ?_
  refine (h2.mid (row j b).reverse (row 0 j).reverse (by simp) rfl).trans ?_
  exact h3.mid (row j b).reverse [] (by simp) (by simp)

/-- Maxima pass a row from the right to the left and a row back. -/
theorem same_peaks_rows {V : List Piece} (hV : IsPeaks V) : ∀ {k n : ℕ}, Fits k V n →
    Same (V ++ (row 0 n).reverse) ((row 0 k).reverse ++ V.map (Piece.shift 1)) ∧
      Same (V.map (Piece.shift 1) ++ row 0 n) (row 0 k ++ V) := by
  induction V using List.reverseRecOn with
  | nil =>
    intro k n h
    cases h
    exact ⟨by simpa using Moves.refl _, by simpa using Moves.refl _⟩
  | append_singleton V p ih =>
    obtain ⟨hV₀, hp⟩ := isPeaks_append.1 hV
    obtain ⟨j, rfl⟩ := hp p List.mem_cons_self
    intro k n h
    obtain ⟨c, hf₀, hfp⟩ := h.exists_split
    obtain ⟨hj, rfl⟩ := Fits.peak_iff.1 hfp
    obtain ⟨e1, e2⟩ := ih hV₀ hf₀
    have f2 : Same ([Piece.peak (j + 1)] ++ row 0 (c + 2)) (row 0 c ++ [.peak j]) := by
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
      simpa [show j + b + 2 = j + 2 + b by omega] using same_peak_row 0 j b
    refine ⟨((same_peak_revRow hj).mid V [] (by simp) (by simp)).trans
      (e1.mid [] [Piece.peak (j + 1)] rfl ?_), (f2.mid (V.map (Piece.shift 1)) [] ?_ rfl).trans
        (e2.mid [] [Piece.peak j] (by simp) (by simp))⟩
    · simp [Piece.shift, Nat.add_comm 1]
    · simp [Piece.shift, Nat.add_comm 1]

/-- Moving a word to the right. -/
theorem Fits.shift {a b : ℕ} {w : List Piece} (h : Fits a w b) (q : ℕ) :
    Fits (q + a) (w.map (Piece.shift q)) (q + b) := by
  induction h with
  | nil a => exact .nil _
  | cross hi _ ih => exact .cross (by omega) ih
  | peak hi _ ih => exact .peak (by omega) ih
  | @valley a b i w hi _ ih => exact Fits.valley (a := q + a) (by omega) ih

theorem IsPeaks.isFlat_map_shift {V : List Piece} (hV : IsPeaks V) (q : ℕ) :
    IsFlat (V.map (Piece.shift q)) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, rfl⟩ := hV p hp
  exact Or.inl ⟨q + i, rfl⟩

theorem IsValleys.isFlat {U : List Piece} (hU : IsValleys U) : IsFlat U :=
  fun x hx => Or.inr (hU x hx)

theorem IsPeaks.isFlat {V : List Piece} (hV : IsPeaks V) : IsFlat V :=
  fun x hx => Or.inl (hV x hx)

/-- A smoothing between two flat words leaves minima and maxima through two strands fewer. -/
theorem Smoothed.exists_form {a a' b : ℕ} {ps w x y : List Piece} {j : ℕ}
    (hw : Smoothed ps w j) (hj : 0 < j) (hps : Fits a' ps a') (hx : Fits a x a')
    (hy : Fits a' y b) (hfx : IsFlat x) (hfy : IsFlat y) :
    ∃ U V k, k + 2 ≤ a' ∧ k ≤ a ∧ k ≤ b ∧ Fits a U k ∧ IsValleys U ∧ Fits k V b ∧ IsPeaks V ∧
      Below (x ++ w ++ y) (U ++ V) 0 := by
  obtain ⟨hflat, -, -, h⟩ := hw.facts
  obtain ⟨x', y', c, rfl, h1, h2, hc⟩ := (h a' hps).2 hj
  obtain ⟨f1, f2⟩ := isFlat_append.1 hflat
  obtain ⟨U, V, k, l1, l2, l3, g1, g2, g3, g4, g5⟩ := exists_turnback_form (hx.append h1)
    (h2.append hy) (isFlat_append.2 ⟨hfx, f1⟩) (isFlat_append.2 ⟨f2, hfy⟩)
  exact ⟨U, V, k, by omega, l1, l3, g1, g2, g3, g4, by simpa [List.append_assoc] using g5⟩

theorem Below.vanishes {p q : List Piece} (h : Below p q 0) {u v : List Piece} {B : ℤ}
    (hq : Vanishes (u ++ q ++ v) B) : Vanishes (u ++ p ++ v) B := by
  simpa using h u v B hq

theorem fits_rev_row {a p m : ℕ} (h : p + m + 1 ≤ a) : Fits a (row p m).reverse a := by
  induction m with
  | zero => exact .nil a
  | succ m ih =>
    rw [row_succ, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append]
    exact Fits.cross (by omega) (ih (by omega))

theorem length_row (p m : ℕ) : (row p m).length = m := by
  simp [row]

/-- **A full twist.** -/
theorem vanishes_fullTwist : ∀ (n : ℕ) (u v : List Piece) (B : ℤ),
    (∀ U V k, Fits n U k → IsValleys U → Fits k V n → IsPeaks V →
      Vanishes (u ++ U ++ V ++ v) (B - n + (k : ℤ) ^ 2)) →
    Vanishes (u ++ times n (twist n) ++ v) B := by
  intro n
  induction n with
  | zero =>
    intro u v B h
    simpa using h [] [] 0 (.nil 0) (by simp [IsValleys]) (.nil 0) (by simp [IsPeaks])
  | succ n ih =>
    intro u v B h
    have hs := same_times_twist (le_refl n)
    rw [Nat.sub_self] at hs
    have hv : Vanishes (u ++ times n (twist n) ++ ((row 0 n).reverse ++ row 0 n ++ v)) B := by
      refine ih u _ B fun U V k hU hU' hV hV' => ?_
      obtain ⟨e1, e2⟩ := same_peaks_rows hV' hV
      have e : Same (u ++ U ++ V ++ ((row 0 n).reverse ++ row 0 n ++ v))
          ((u ++ U) ++ ((row 0 k).reverse ++ row 0 k) ++ (V ++ v)) :=
        (e1.mid (u ++ U) (row 0 n ++ v) (by simp) rfl).trans
          (e2.mid (u ++ U ++ (row 0 k).reverse) v (by simp) (by simp))
      refine e.vanishes (vanishes_of_smoothed ?_ fun w j hw => ?_)
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨c, -, -, rfl⟩ := mem_row.1 (List.mem_reverse.1 hx)
          exact ⟨c, rfl⟩
        · obtain ⟨c, -, -, rfl⟩ := mem_row.1 hx
          exact ⟨c, rfl⟩
      simp only [List.length_append, List.length_reverse, length_row, Nat.cast_add]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · obtain rfl := hw.facts.2.2.1 rfl
        have h' := h U V (k + 1) hU.succ hU' hV.succ hV'
        simp only [List.append_nil, List.append_assoc] at h' ⊢
        refine h'.mono ?_
        push_cast
        nlinarith
      · obtain ⟨U', V', k', l1, -, -, g1, g2, g3, g4, g5⟩ := hw.exists_form hj
          ((fits_rev_row (by omega)).append (fits_row (p := 0) (m := k) (by omega))) hU.succ
          hV.succ hU'.isFlat hV'.isFlat
        have h' := h U' V' k' g1 g2 g3 g4
        have hjk : j ≤ k + k := by
          simpa [length_row] using hw.facts.2.1
        rw [List.append_assoc u U' V'] at h'
        have hb := (g5.vanishes h').mono (B' := B - n + (k : ℤ) ^ 2 + (k + k) - 2 * j) ?_
        · simpa [List.append_assoc] using hb
        have hk' : (k' : ℤ) + 1 ≤ k := by omega
        push_cast
        nlinarith [mul_le_mul hk' hk' (by positivity) (by positivity)]
    rw [times_succ' n (twist (n + 1))]
    refine (Same.mid hs u (twist (n + 1) ++ v) (by simp) rfl).vanishes ?_
    simpa [twist, List.append_assoc] using hv

/-- **A full twist without one of its rows.** -/
theorem vanishes_partTwist (m : ℕ) (u v : List Piece) (B : ℤ)
    (h : ∀ U V k, Fits (m + 1) U k → IsValleys U → Fits k V (m + 1) → IsFlat V →
      Vanishes (u ++ U ++ V ++ v) (B - m + ((k : ℤ) ^ 2 - k))) :
    Vanishes (u ++ times m (twist (m + 1)) ++ v) B := by
  have hs := same_times_twist (le_refl m)
  rw [Nat.sub_self] at hs
  refine (Same.mid hs u v rfl rfl).vanishes ?_
  have hv : Vanishes (u ++ times m (twist m) ++ ((row 0 m).reverse ++ v)) B := by
    refine vanishes_fullTwist m u _ B fun U V k hU hU' hV hV' => ?_
    have e : Same (u ++ U ++ V ++ ((row 0 m).reverse ++ v))
        ((u ++ U) ++ (row 0 k).reverse ++ (V.map (Piece.shift 1) ++ v)) :=
      (same_peaks_rows hV' hV).1.mid (u ++ U) v (by simp) (by simp)
    refine e.vanishes (vanishes_of_smoothed ?_ fun w j hw => ?_)
    · intro x hx
      obtain ⟨c, -, -, rfl⟩ := mem_row.1 (List.mem_reverse.1 hx)
      exact ⟨c, rfl⟩
    simp only [List.length_reverse, length_row]
    have hV1 : Fits (k + 1) (V.map (Piece.shift 1)) (m + 1) := by
      simpa [Nat.add_comm 1] using hV.shift 1
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · obtain rfl := hw.facts.2.2.1 rfl
      have h' := h U _ (k + 1) hU.succ hU' hV1 (hV'.isFlat_map_shift 1)
      simp only [List.append_nil, List.append_assoc] at h' ⊢
      refine h'.mono ?_
      push_cast
      nlinarith
    · obtain ⟨U', V', k', l1, -, -, g1, g2, g3, g4, g5⟩ := hw.exists_form hj
        (fits_rev_row (by omega)) hU.succ hV1 hU'.isFlat (hV'.isFlat_map_shift 1)
      have h' := h U' V' k' g1 g2 g3 g4.isFlat
      have hjk : j ≤ k := by simpa [length_row] using hw.facts.2.1
      rw [List.append_assoc u U' V'] at h'
      have hb := (g5.vanishes h').mono (B' := B - m + (k : ℤ) ^ 2 + k - 2 * j) ?_
      · simpa [List.append_assoc] using hb
      have hk' : (k' : ℤ) + 1 ≤ k := by omega
      nlinarith [mul_le_mul hk' hk' (by positivity) (by positivity)]
  simpa [List.append_assoc] using hv

end PlatWord

end KhovanovB
