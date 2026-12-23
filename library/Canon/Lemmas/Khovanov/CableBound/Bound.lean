/-
The rank of the cables of the kinked diagram in homological degree zero.
-/
import Canon.Lemmas.Khovanov.CableBound.BoundBase
import Canon.Lemmas.Khovanov.CableBound.Crude

/-!
# The rank of the cables of the kinked diagram

The curls of the cable of the kinked diagram on `n` strands are six full twists.  At the last
crossing of six full twists but some crossings of the last row one smoothing leaves fewer
crossings of that row, and the other leaves, once a maximum has run around the cable and through
the twists, the same word on two strands fewer.  So the rank in homological degree zero is
bounded by a multiset of quantum degrees of size twice a binomial coefficient, one of which lies
below the degrees of the bound of Rasmussen.

## Main definitions and results

* `KhovanovB.PlatWord.rank_cableWord_le`: the bound for a cube drawn by the cable.
* `KhovanovB.PlatWord.sum_count_degrees_lt`: the count of the bounding degrees.
-/

namespace KhovanovB

open PermCube

namespace PlatWord

/-- Six full twists but the last crossings of the last row, in the cable. -/
def gWord (n i : ℕ) : List Piece := around n (times (6 * n - 1) (twist n) ++ row 0 i)

/-- The quantum degrees that bound the rank of `gWord (2 * r + 1) i` in its highest degree. -/
def degrees : ℕ → ℕ → Multiset ℤ
  | 0, _ => {13, 9}
  | _ + 1, 0 => 0
  | r + 1, i + 1 =>
    (degrees (r + 1) i).map (· - 1) +
      if i ≤ 2 * r then (degrees r i).map (· + 37)
      else (degrees r (2 * r)).map (· + 36) + (degrees r (2 * r)).map (· + 32)

theorem count_map_add (s : Multiset ℤ) (c k : ℤ) : (s.map (· + c)).count k = s.count (k - c) := by
  conv_lhs => rw [← sub_add_cancel k c]
  exact Multiset.count_map_eq_count' _ s (add_left_injective c) _

theorem count_map_sub (s : Multiset ℤ) (c k : ℤ) : (s.map (· - c)).count k = s.count (k + c) := by
  simpa [sub_eq_add_neg] using count_map_add s (-c) k

/-- A circle in a part of a word. -/
theorem RankLE.of_circle {u v : List Piece} {i : ℕ} {a : List Piece}
    (ha : a = u ++ [.peak i, .valley i] ++ v) {h : ℤ} {b : ℤ → ℕ} (hq : RankLE (u ++ v) h b) :
    RankLE a h fun k => b (k - 2) + b (k + 2) := fun n C hC k => by
  obtain ⟨D, hD, hle⟩ := exists_free_circle (ha ▸ hC)
  exact (hle h k).trans (add_le_add (hq n D hD _) (hq n D hD _))

/-- The minimum and maximum left by a crossing before the last place of the last row: the
maximum runs around the cable and leaves the word on two strands fewer. -/
theorem rankLE_turnback {n i : ℕ} (hi : i + 3 ≤ n) {h : ℤ} (b : ℤ → ℕ) {b' : ℤ → ℕ}
    (hb : ∀ k, b (k - 36) ≤ b' k) (hq : RankLE (gWord (n - 2) i) (h - 12) b) :
    RankLE (around n (times (6 * n - 1) (twist n) ++ row 0 i ++ [.valley i] ++ [.peak i])) h
      b' := by
  have hw : Fits n (times (6 * n - 1) (twist n) ++ row 0 i ++ [Piece.valley i]) (n - 2) :=
    (((fits_twist n).times _).append (fits_row (by omega))).append
      (Fits.valley_iff.2 ⟨by omega, by omega⟩)
  refine (same_around (j := i) (by omega) hw).rankLE [] [] (by simp) ?_
  refine (moves_peak_twists hi).rankLE (top (n - 2)) (row 0 i ++ [.valley i] ++ bottom (n - 2))
    (by simp [around, List.append_assoc]) b (by simpa [sub_eq_add_neg] using hb) ?_
  refine (same_peak_row_left (i := i + 1) (p := 0) (m := i) (by omega)).rankLE
    (top (n - 2) ++ times (6 * (n - 2) - 1) (twist (n - 2))) ([.valley i] ++ bottom (n - 2))
    (by simp) ?_
  refine (same_zigzag_right i).rankLE
    (top (n - 2) ++ times (6 * (n - 2) - 1) (twist (n - 2)) ++ row 0 i) (bottom (n - 2))
    (by simp) ?_
  simpa [gWord, around, List.append_assoc, sub_eq_add_neg] using hq

/-- The minimum and maximum left by the last crossing of the last row: the maximum ends on a
circle beside the word on two strands fewer. -/
theorem rankLE_turnback_top {m : ℕ} {h : ℤ} (b : ℤ → ℕ) {b' : ℤ → ℕ}
    (hb : ∀ k, b (k - 35) + b (k - 31) ≤ b' k)
    (hq : RankLE (around m (times (6 * m) (twist m))) (h - 11) b) :
    RankLE (around (m + 2) (times (6 * (m + 2) - 1) (twist (m + 2)) ++ row 0 m ++ [.valley m] ++
      [.peak m])) h b' := by
  have hw : Fits (m + 2) (times (6 * (m + 2) - 1) (twist (m + 2)) ++ row 0 m ++
      [Piece.valley m]) (m + 2 - 2) :=
    (((fits_twist _).times _).append (fits_row (by omega))).append
      (Fits.valley_iff.2 ⟨by omega, by omega⟩)
  refine (same_around (j := m) le_rfl hw).rankLE [] [] (by simp) ?_
  rw [Nat.add_sub_cancel]
  have e := moves_peak_twists_top (n := m + 2) (by omega)
  rw [Nat.add_sub_cancel] at e
  refine e.rankLE (top m) (bottom m) (by simp [around, List.append_assoc])
    (fun k => b (k - 2) + b (k + 2)) (fun k => ?_) ?_
  · convert hb k using 3 <;> ring
  refine RankLE.of_circle (u := top m ++ times (6 * m) (twist m)) (v := bottom m) (i := m)
    (by simp) ?_
  simpa [around, List.append_assoc, sub_eq_add_neg] using hq

/-- A crossing resolved. -/
theorem RankLE.of_resolution {u v : List Piece} {i : ℕ} {a : List Piece}
    (ha : a = u ++ [σ i] ++ v) {h : ℤ} {b₀ b₁ b' : ℤ → ℕ}
    (hb : ∀ k, b₀ (k + 1) + b₁ (k - 1) ≤ b' k) (h₀ : RankLE (u ++ v) (h + 1) b₀)
    (h₁ : RankLE (u ++ [.valley i, .peak i] ++ v) (h - 1) b₁) : RankLE a h b' :=
  fun N C hC k => by
    obtain ⟨m, D, -, hD, hle⟩ := exists_resolution (v := true) (ha ▸ hC)
    refine (hle h k).trans ((add_le_add (h₀ m _ ?_ _) (h₁ m _ (hD true) _)).trans (hb k))
    simpa [smoothing] using hD false

/-- The last crossing resolved. -/
theorem rankLE_gWord_succ {n i : ℕ} {h : ℤ} {b₀ b₁ b' : ℤ → ℕ}
    (hb : ∀ k, b₀ (k + 1) + b₁ (k - 1) ≤ b' k) (h₀ : RankLE (gWord n i) (h + 1) b₀)
    (h₁ : RankLE (around n (times (6 * n - 1) (twist n) ++ row 0 i ++ [.valley i] ++ [.peak i]))
      (h - 1) b₁) : RankLE (gWord n (i + 1)) h b' :=
  RankLE.of_resolution (u := top n ++ times (6 * n - 1) (twist n) ++ row 0 i) (v := bottom n)
    (i := i) (by simp [gWord, around, row_succ, List.append_assoc]) hb
    (by simpa [gWord, around, List.append_assoc] using h₀)
    (by simpa [around, List.append_assoc] using h₁)

theorem gWord_top (m : ℕ) :
    gWord (m + 1) m = around (m + 1) (times (6 * (m + 1)) (twist (m + 1))) := by
  conv_rhs => rw [show 6 * (m + 1) = 6 * (m + 1) - 1 + 1 by omega, times_succ']
  rfl

/-- **The rank of six full twists but some crossings in the highest degree.** -/
theorem rankLE_gWord : ∀ r i : ℕ, i ≤ 2 * r →
    RankLE (gWord (2 * r + 1) i) (14 * r + 5 - i) fun k => (degrees r i).count k
  | 0, i, hi => by
    obtain rfl : i = 0 := by omega
    intro n C hC k
    simpa [degrees] using rank_around_one_le (C := C) hC k
  | r + 1, 0, _ => by
    intro n C hC k
    rw [(vanishes_around_twists (by omega : 1 ≤ 2 * (r + 1) + 1)) n C (by simpa [gWord] using hC)
      _ k (by push_cast; omega)]
    exact Nat.zero_le _
  | r + 1, i + 1, hi => by
    have h₀ := rankLE_gWord (r + 1) i (by omega)
    by_cases h : i ≤ 2 * r
    · have h₁ := rankLE_gWord r i h
      refine rankLE_gWord_succ (b₀ := fun k => (degrees (r + 1) i).count k)
        (b₁ := fun k => (degrees r i).count (k - 36)) (fun k => ?_) ?_
        (rankLE_turnback (by omega) (fun k => (degrees r i).count k) (fun k => le_rfl) ?_)
      · rw [degrees, if_pos h, Multiset.count_add, count_map_sub, count_map_add,
          show k - 1 - 36 = k - 37 by ring]
      · rw [show 14 * ((r + 1 : ℕ) : ℤ) + 5 - ((i + 1 : ℕ) : ℤ) + 1 =
          14 * ((r + 1 : ℕ) : ℤ) + 5 - (i : ℤ) by push_cast; ring]
        exact h₀
      · rw [show 2 * (r + 1) + 1 - 2 = 2 * r + 1 by omega,
          show 14 * ((r + 1 : ℕ) : ℤ) + 5 - ((i + 1 : ℕ) : ℤ) - 1 - 12 =
          14 * (r : ℤ) + 5 - (i : ℤ) by push_cast; ring]
        exact h₁
    · obtain rfl : i = 2 * r + 1 := by omega
      have h₁ := rankLE_gWord r (2 * r) le_rfl
      refine rankLE_gWord_succ (b₀ := fun k => (degrees (r + 1) (2 * r + 1)).count k)
        (b₁ := fun k => (degrees r (2 * r)).count (k - 35) + (degrees r (2 * r)).count (k - 31))
        (fun k => ?_) ?_ ?_
      · conv_rhs => rw [degrees, if_neg h]
        rw [Multiset.count_add, Multiset.count_add, count_map_sub, count_map_add, count_map_add,
          show k - 1 - 35 = k - 36 by ring, show k - 1 - 31 = k - 32 by ring]
      · rw [show 14 * ((r + 1 : ℕ) : ℤ) + 5 - ((2 * r + 1 + 1 : ℕ) : ℤ) + 1 =
          14 * ((r + 1 : ℕ) : ℤ) + 5 - ((2 * r + 1 : ℕ) : ℤ) by push_cast; ring]
        exact h₀
      · refine rankLE_turnback_top (m := 2 * r + 1) (fun k => (degrees r (2 * r)).count k)
          (fun k => le_rfl) ?_
        rw [← gWord_top, show 14 * ((r + 1 : ℕ) : ℤ) + 5 - ((2 * r + 1 + 1 : ℕ) : ℤ) - 1 - 11 =
          14 * (r : ℤ) + 5 - ((2 * r : ℕ) : ℤ) by push_cast; ring]
        exact h₁

/-- The number of the quantum degrees. -/
theorem card_degrees : ∀ r i : ℕ, i ≤ 2 * r →
    Multiset.card (degrees r i) = 2 * Nat.choose (i + 1) (r + 1)
  | 0, i, hi => by
    obtain rfl : i = 0 := by omega
    simp [degrees]
  | r + 1, 0, _ => by simp [degrees, Nat.choose_eq_zero_of_lt]
  | r + 1, i + 1, hi => by
    have h₀ := card_degrees (r + 1) i (by omega)
    rw [degrees, Multiset.card_add, Multiset.card_map, h₀, Nat.choose_succ_succ' (i + 1) (r + 1)]
    by_cases h : i ≤ 2 * r
    · rw [if_pos h, Multiset.card_map, card_degrees r i h]
      ring
    · obtain rfl : i = 2 * r + 1 := by omega
      rw [if_neg h, Multiset.card_add, Multiset.card_map, Multiset.card_map,
        card_degrees r (2 * r) le_rfl, Nat.choose_succ_succ' (2 * r + 1) r]
      have := Nat.choose_symm_half r
      omega

/-- One of them lies low. -/
theorem mem_degrees : ∀ r : ℕ, 32 * (r : ℤ) + 9 ∈ degrees r (2 * r)
  | 0 => by simp [degrees]
  | r + 1 => by
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, degrees, if_neg (by omega)]
    refine Multiset.mem_add.2 (Or.inr (Multiset.mem_add.2 (Or.inr ?_)))
    exact Multiset.mem_map.2 ⟨_, mem_degrees r, by push_cast; ring⟩

theorem sum_count_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) (hf : Function.Injective f)
    (m : Multiset ℤ) (p : ℤ → Prop) [DecidablePred p] (hs : ∀ j ∈ s, p (f j)) :
    ∑ j ∈ s, m.count (f j) ≤ Multiset.card (m.filter p) := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.count_cons, Finset.sum_add_distrib]
    have h1 : ∑ j ∈ s, (if f j = a then 1 else 0) ≤ if p a then 1 else 0 := by
      by_cases ha : ∃ j ∈ s, f j = a
      · obtain ⟨j, hj, rfl⟩ := ha
        rw [if_pos (hs j hj), Finset.sum_eq_single_of_mem j hj fun b _ hb => if_neg (hf.ne hb),
          if_pos rfl]
      · rw [Finset.sum_eq_zero fun j hj => if_neg fun h => ha ⟨j, hj, h⟩]
        exact Nat.zero_le _
    by_cases ha : p a
    · rw [Multiset.filter_cons_of_pos _ ha, Multiset.card_cons]
      rw [if_pos ha] at h1
      exact add_le_add ih h1
    · rw [Multiset.filter_cons_of_neg _ ha]
      rw [if_neg ha] at h1
      simpa using add_le_add ih h1

/-- A cube drawn by the cable has, in the degree `-1`, at most as many dimensions in a quantum
degree as the multiset of degrees has. -/
theorem rank_cableWord_le (r : ℕ) {N : ℕ} {C : PermCube N}
    (hC : C.Draws (cableWord (2 * r + 1))) (j : ℤ) :
    C.rank (-1) (2 * j - 3) ≤ (degrees r (2 * r)).count (2 * j + (36 * r + 15)) := by
  obtain ⟨N', C', hC', e⟩ := moves_kinkCables (n := 2 * r + 1) (by omega) 6
    (top (2 * r + 1)) (bottom (2 * r + 1)) N C (by simpa [cableWord, around] using hC)
  have hle := rankLE_gWord r (2 * r) le_rfl N' C'
    (by rw [gWord_top]; simpa [around] using hC')
  rw [e]
  convert hle (2 * j + (36 * r + 15)) using 2 <;> push_cast <;> ring

/-- **The bound for the cable.**  Quantum degrees that avoid the least of the bounding degrees
count less than twice the binomial coefficient `C(2 r + 1, r)` of them. -/
theorem sum_count_degrees_lt {ι : Type*} (r : ℕ) (s : Finset ι) (f : ι → ℤ)
    (hf : Function.Injective f) (hs : ∀ j ∈ s, f j ≠ 32 * (r : ℤ) + 9) :
    ∑ j ∈ s, (degrees r (2 * r)).count (f j) < 2 * Nat.choose (2 * r + 1) r := by
  refine lt_of_le_of_lt (sum_count_le s f hf _ (fun k => k ≠ 32 * (r : ℤ) + 9) hs) ?_
  refine lt_of_lt_of_le (Multiset.card_lt_card (lt_of_le_of_ne (Multiset.filter_le _ _) fun h =>
    Multiset.of_mem_filter (p := fun k => k ≠ 32 * (r : ℤ) + 9) (h.symm ▸ mem_degrees r) rfl)) ?_
  rw [card_degrees r (2 * r) le_rfl, Nat.choose_symm_half r]

end PlatWord

end KhovanovB
