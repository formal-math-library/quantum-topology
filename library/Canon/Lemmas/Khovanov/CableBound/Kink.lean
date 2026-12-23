/-
The cable of a curl is a full twist and one curl for every strand.
-/
import Canon.Lemmas.Khovanov.CableBound.Twist

/-!
# The cable of a curl

The crossing of two bands, closed up on the left, loses one closing strand at a time: the
innermost closing strand passes a single crossing after the last row of the grid has been moved
past the twists already made, and leaves a curl.

## Main results

* `KhovanovB.PlatWord.moves_kinkCable`: the cable of a curl is `twist n` repeated `n` times.
* `KhovanovB.PlatWord.moves_kinkCables`: six of them.
-/

namespace KhovanovB

namespace PlatWord

/-- A word closed up on the left by `a` nested pairs. -/
def closeLeft (a : ℕ) (w : List Piece) : List Piece :=
  peaks 0 a ++ w.map (Piece.shift a) ++ valleys 0 a

theorem rows_succ (k b : ℕ) : rows (k + 1) b = (rows k b).map (Piece.shift 1) ++ row 0 b := by
  simp only [rows, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    show k + 1 - 1 - k = 0 by omega, List.map_flatten, List.map_map]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  rw [Function.comp_apply, map_shift_row]
  congr 1
  omega

theorem kinkCable_eq (n : ℕ) : kinkCable n = closeLeft n (rows n n) := by
  rw [kinkCable, closeLeft, grid_eq_map]

theorem mem_rows {k b : ℕ} {x : Piece} (h : x ∈ rows k b) : ∃ c, x = σ c := by
  simp only [rows, List.mem_flatten, List.mem_map] at h
  obtain ⟨l, ⟨i, -, rfl⟩, hx⟩ := h
  obtain ⟨c, -, -, rfl⟩ := mem_row.1 hx
  exact ⟨c, rfl⟩

theorem peaks_succ (p n : ℕ) : peaks p (n + 1) = peaks p n ++ [.peak (p + n)] := by
  simp [peaks, List.range_succ]

theorem valleys_succ (p n : ℕ) : valleys p (n + 1) = .valley (p + n) :: valleys p n := by
  simp only [valleys, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_sub_cancel,
    Nat.sub_zero]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  congr 1
  omega

/-- **One closing strand** passes a single crossing and leaves a curl. -/
theorem moves_closeLeft {a : ℕ} {w₁ w₂ : List Piece}
    (h₁ : ∀ x ∈ w₁, ∃ c, x = σ (c + 1)) (h₂ : ∀ x ∈ w₂, ∃ c, x = σ (c + 1)) :
    Moves (closeLeft (a + 1) (w₁ ++ [σ 0] ++ w₂))
      (closeLeft a (w₁.map (Piece.lower 1) ++ w₂.map (Piece.lower 1))) (1, 3) := by
  have e : ∀ {w : List Piece}, (∀ x ∈ w, ∃ c, x = σ (c + 1)) →
      (w.map (Piece.shift (a + 1))).map (Piece.lower 2) =
        (w.map (Piece.lower 1)).map (Piece.shift a) := fun hw => by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨c, rfl⟩ := hw x hx
    simp only [Function.comp_apply, σ, Piece.shift, Piece.lower]
    congr 1
    omega
  have p1 : Same ([Piece.peak a] ++ w₁.map (Piece.shift (a + 1)))
      ((w₁.map (Piece.lower 1)).map (Piece.shift a) ++ [.peak a]) := by
    rw [← e h₁]
    refine same_past (Piece.lower 2) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c, rfl⟩ := h₁ y hy
    simp only [σ, Piece.shift, Piece.lower]
    rw [show a + 1 + (c + 1) = a + c + 2 by omega, Nat.add_sub_cancel]
    exact same_peak_cross_right (by omega) true
  have p2 : Same (w₂.map (Piece.shift (a + 1)) ++ [Piece.valley a])
      ([Piece.valley a] ++ (w₂.map (Piece.lower 1)).map (Piece.shift a)) := by
    rw [← e h₂]
    refine same_past' (Piece.lower 2) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c, rfl⟩ := h₂ y hy
    simp only [σ, Piece.shift, Piece.lower]
    rw [show a + 1 + (c + 1) = a + c + 2 by omega, Nat.add_sub_cancel]
    exact same_cross_valley_right (by omega) true
  have c1 : Moves [Piece.peak a, σ (a + 1), .valley a] [] (1, 3) :=
    Same.trans_moves ((same_turn_peak' a true).mid [] [Piece.valley a] rfl rfl)
      (Moves.trans_same
        (((moves_curl_valley a false).left [Piece.peak (a + 1)]).of_eq (by simp [curlShift]))
        (same_zigzag_right a))
  simp only [closeLeft, peaks_succ, valleys_succ, Nat.zero_add, List.map_append, List.map_cons,
    List.map_nil, σ, Piece.shift, Nat.add_zero]
  refine Same.trans_moves (p1.mid (peaks 0 a)
    ([σ (a + 1)] ++ w₂.map (Piece.shift (a + 1)) ++ Piece.valley a :: valleys 0 a)
    (by simp [σ]) rfl) ?_
  refine Same.trans_moves (p2.mid
    (peaks 0 a ++ (w₁.map (Piece.lower 1)).map (Piece.shift a) ++ [Piece.peak a, σ (a + 1)])
    (valleys 0 a) (by simp) rfl) ?_
  exact c1.mid (peaks 0 a ++ (w₁.map (Piece.lower 1)).map (Piece.shift a))
    ((w₂.map (Piece.lower 1)).map (Piece.shift a) ++ valleys 0 a) (by simp) (by simp)

/-- The grid closed up over twists. -/
theorem moves_closeLeft_rows (c : ℕ) : ∀ k t : ℕ,
    Moves (closeLeft k (rows k (c + 1) ++ times t (twist (c + 1))))
      (times (t + k) (twist (c + 1))) ((k : ℤ), 3 * (k : ℤ)) := by
  have hshift : ∀ x : List Piece, x.map (Piece.shift 0) = x := fun x => by
    rw [List.map_congr_left (fun p _ => p.shift_zero)]
    exact List.map_id' x
  have hlow : ∀ p m : ℕ, (row (p + 1) m).map (Piece.lower 1) = row p m := fun p m => by
    rw [map_lower_row (by omega), Nat.add_sub_cancel]
  intro k
  induction k with
  | zero =>
    intro t
    simp only [closeLeft, rows, peaks, valleys, List.range_zero, List.map_nil, List.flatten_nil,
      List.nil_append, List.append_nil, hshift, Nat.add_zero, Nat.cast_zero, mul_zero]
    exact Moves.refl _
  | succ k ih =>
    intro t
    have s : ∀ s : ℕ, Same (row (k + 1) (c + 1) ++ times s (row (k + 1) c))
        (times s (row (k + 2) c) ++ row (k + 1) (c + 1)) := by
      intro s
      induction s with
      | zero => simpa using Moves.refl _
      | succ s ihs =>
        rw [times_succ' s (row (k + 1) c), times_succ' s (row (k + 2) c)]
        refine (ihs.mid [] (row (k + 1) c) (by simp) rfl).trans ?_
        exact (same_row_row (p := k + 1) (q := k + 1) (m := c) (L := c + 1) le_rfl (by omega)).mid
          (times s (row (k + 2) c)) [] (by simp) (by simp)
    have st : Same (closeLeft (k + 1) (rows (k + 1) (c + 1) ++ times t (twist (c + 1))))
        (closeLeft (k + 1)
          (((rows k (c + 1)).map (Piece.shift 1) ++ times t (row 1 c)) ++ [σ 0] ++ row 1 c)) := by
      have e1 : [σ (k + 1)] ++ row (k + 2) c = row (k + 1) (c + 1) := (row_succ' (k + 1) c).symm
      refine (s t).mid
        (peaks 0 (k + 1) ++ (rows k (c + 1)).map (Piece.shift (k + 2))) (valleys 0 (k + 1)) ?_ ?_
      · simp [closeLeft, rows_succ, twist, map_times, map_shift_row, List.map_map,
        Function.comp_def,
          Piece.shift_shift]
      · rw [← e1]
        simp [closeLeft, map_times, map_shift_row, List.map_map, Function.comp_def,
          Piece.shift_shift, show (σ 0).shift (k + 1) = σ (k + 1) from rfl]
    have h1 : ∀ x ∈ (rows k (c + 1)).map (Piece.shift 1) ++ times t (row 1 c),
        ∃ d, x = σ (d + 1) := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨d, rfl⟩ := mem_rows hy
        exact ⟨d, by simp [σ, Piece.shift, Nat.add_comm]⟩
      · obtain ⟨d, hd, -, rfl⟩ := mem_row.1 (mem_times hx)
        exact ⟨d - 1, by simp only [σ]; congr 1; omega⟩
    have h2 : ∀ x ∈ row 1 c, ∃ d, x = σ (d + 1) := by
      intro x hx
      obtain ⟨d, hd, -, rfl⟩ := mem_row.1 hx
      exact ⟨d - 1, by simp only [σ]; congr 1; omega⟩
    have e : ((rows k (c + 1)).map (Piece.shift 1) ++ times t (row 1 c)).map (Piece.lower 1) ++
        (row 1 c).map (Piece.lower 1) = rows k (c + 1) ++ times (t + 1) (twist (c + 1)) := by
      rw [List.map_append, map_times, hlow, times_succ' t, List.map_map,
        List.map_congr_left (g := id) fun x hx => by
          obtain ⟨d, rfl⟩ := mem_rows hx
          simp [σ, Piece.shift, Piece.lower]]
      simp [twist]
    have h3 := moves_closeLeft (a := k) h1 h2
    rw [e] at h3
    rw [show t + (k + 1) = t + 1 + k by omega]
    exact ((st.trans_moves h3).trans (ih (t + 1))).of_eq
      (by push_cast; exact Prod.ext (by simp; ring) (by simp; ring))

/-- **The cable of a curl** is a full twist, one curl for every strand. -/
theorem moves_kinkCable {n : ℕ} (hn : 1 ≤ n) :
    Moves (kinkCable n) (times n (twist n)) ((n : ℤ), 3 * (n : ℤ)) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := moves_closeLeft_rows c (c + 1) 0
  rwa [times_zero, List.append_nil, Nat.zero_add, ← kinkCable_eq] at h

/-- **The cables of several curls** are so many full twists. -/
theorem moves_kinkCables {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Moves (times m (kinkCable n)) (times (m * n) (twist n))
      ((m : ℤ) * n, 3 * ((m : ℤ) * n)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, times_zero, zero_mul, mul_zero]
    exact Moves.refl _
  | succ m ih =>
    rw [times_succ' m (kinkCable n), Nat.succ_mul, times_add (m * n) n]
    exact ((ih.right (kinkCable n)).trans
      ((moves_kinkCable hn).left (times (m * n) (twist n)))).of_eq
      (by push_cast; exact Prod.ext (by simp; ring) (by simp; ring))

end PlatWord

end KhovanovB
