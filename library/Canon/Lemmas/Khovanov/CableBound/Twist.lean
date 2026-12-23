/-
Powers of the cyclic row of crossings and maxima sliding through them.
-/
import Canon.Lemmas.Khovanov.CableBound.WordCalculus

/-!
# Twists

The row `twist n` is an `n`-th of a full twist.  A crossing passes it one place further to the
left, so its powers split off the powers of the smaller row; a maximum moves one place to the
left through it without a shift and jumps from the left end to the right through two of them at
the cost of two curls.

## Main results

* `KhovanovB.PlatWord.same_times_twist`: splitting off the smaller twist.
* `KhovanovB.PlatWord.moves_peak_cycles`: a maximum through full twists.
* `KhovanovB.PlatWord.moves_peak_partTwist`, `KhovanovB.PlatWord.moves_peak_partTwist_top`: the
  two cases that occur at the crossings of a full twist.
* `KhovanovB.PlatWord.moves_peak_twists`, `KhovanovB.PlatWord.moves_peak_twists_top`: the two
  cases that occur at the crossings of six full twists.
-/

namespace KhovanovB

namespace PlatWord

/-- A move of another bidegree that is the same. -/
theorem Moves.of_eq {p q : List Piece} {d d' : ℤ × ℤ} (h : Moves p q d) (e : d = d') :
    Moves p q d' :=
  e ▸ h

@[simp]
theorem times_zero (w : List Piece) : times 0 w = [] :=
  rfl

theorem times_succ (m : ℕ) (w : List Piece) : times (m + 1) w = w ++ times m w := by
  simp [times, List.replicate_succ]

theorem times_add (a b : ℕ) (w : List Piece) : times (a + b) w = times a w ++ times b w := by
  simp only [times, List.replicate_add, List.flatten_append]

theorem times_succ' (m : ℕ) (w : List Piece) : times (m + 1) w = times m w ++ w := by
  rw [times_add, times_succ, times_zero, List.append_nil]

theorem mem_times {m : ℕ} {w : List Piece} {x : Piece} (h : x ∈ times m w) : x ∈ w := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    rw [times_succ, List.mem_append] at h
    exact h.elim id ih

theorem map_times (f : Piece → Piece) (m : ℕ) (w : List Piece) :
    (times m w).map f = times m (w.map f) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [times_succ, times_succ, List.map_append, ih]

theorem Fits.times {a : ℕ} {w : List Piece} (h : Fits a w a) (m : ℕ) :
    Fits a (PlatWord.times m w) a := by
  induction m with
  | zero => exact .nil a
  | succ m ih => rw [times_succ]; exact h.append ih

theorem fits_twist (n : ℕ) : Fits n (twist n) n := by
  rcases n with _ | n
  · exact .nil 0
  · exact fits_row (by omega)

/-- A shorter row below a row moves above it, one place to the right. -/
theorem same_row_row {p q m L : ℕ} (hp : p ≤ q) (h : q + m + 1 ≤ p + L) :
    Same (row p L ++ row q m) (row (q + 1) m ++ row p L) := by
  induction m with
  | zero => simpa using Moves.refl _
  | succ m ih =>
    rw [row_succ, row_succ]
    refine ((ih (by omega)).mid [] [σ (q + m)] (by simp) rfl).trans ?_
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show p ≤ q + m by omega)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show a + 2 ≤ L by omega)
    rw [ha, hb]
    exact (same_row_cross (p := p) (a := a) (b := b)).mid (row (q + 1) m) [] (by simp)
      (by simp [show q + 1 + m = p + a + 1 by omega])

/-- **The powers of the row split off those of the smaller row.** -/
theorem same_times_twist {n j : ℕ} (h : j ≤ n) :
    Same (times j (twist (n + 1))) (times j (twist n) ++ (row (n - j) j).reverse) := by
  induction j with
  | zero => simpa using Moves.refl _
  | succ j ih =>
    rw [times_succ' j (twist (n + 1))]
    refine ((ih (by omega)).mid [] (twist (n + 1)) (by simp) rfl).trans ?_
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show j + 1 + t - (j + 1) = t by omega, show j + 1 + t - j = t + 1 by omega,
      times_succ' j (twist (j + 1 + t))]
    have h1 : ∀ i, i ≤ j → Same ((row (t + 1) i).reverse ++ twist (j + 1 + t + 1))
        (twist (j + 1 + t + 1) ++ (row t i).reverse) := by
      intro i
      induction i with
      | zero => intro _; simpa using Moves.refl _
      | succ i ih' =>
        intro hi
        rw [row_succ, row_succ, List.reverse_append, List.reverse_append]
        refine ((ih' (by omega)).mid [σ (t + 1 + i)] [] (by simp) rfl).trans ?_
        -- the crossing passes the row
        have key : Same ([σ (t + 1 + i)] ++ twist (j + 1 + t + 1))
            (twist (j + 1 + t + 1) ++ [σ (t + i)]) := by
          obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show t + i + 2 ≤ j + 1 + t by omega)
          rw [show twist (j + 1 + t + 1) = row 0 (t + i + 2 + b) by simp [twist, hb]]
          have e := same_row_cross_rev (p := 0) (a := t + i) (b := b)
          rw [show 0 + (t + i) + 1 = t + 1 + i by omega, Nat.zero_add] at e
          exact e
        exact key.mid [] (row t i).reverse (by simp) (by simp)
    refine ((h1 j le_rfl).mid (times j (twist (j + 1 + t))) [] (by simp) rfl).trans ?_
    have e : twist (j + 1 + t + 1) = twist (j + 1 + t) ++ [σ (t + j)] := by
      simp only [twist, show j + 1 + t + 1 - 1 = (j + t) + 1 by omega,
        show j + 1 + t - 1 = j + t by omega, row_succ, Nat.zero_add, Nat.add_comm t j]
    rw [e, row_succ, List.reverse_append]
    simpa [List.append_assoc] using Moves.refl _
where
  same_row_cross_rev {p a b : ℕ} :
      Same ([σ (p + a + 1)] ++ row p (a + 2 + b)) (row p (a + 2 + b) ++ [σ (p + a)]) := by
    rw [row_add p (a + 2) b, row_succ, row_succ, show p + (a + 2) = p + a + 2 by omega,
      show p + (a + 1) = p + a + 1 by omega]
    have h1 : Same ([σ (p + a)] ++ row (p + a + 2) b) (row (p + a + 2) b ++ [σ (p + a)]) := by
      simpa using same_past (x := σ (p + a)) id (w := row (p + a + 2) b) fun x hx => by
        obtain ⟨c, hc, -, rfl⟩ := mem_row.1 hx
        exact same_cross_cross (Or.inl (by omega)) true true
    have h2 : Same ([σ (p + a + 1)] ++ row p a) (row p a ++ [σ (p + a + 1)]) := by
      simpa using same_past (x := σ (p + a + 1)) id (w := row p a) fun x hx => by
        obtain ⟨c, -, hc, rfl⟩ := mem_row.1 hx
        exact same_cross_cross (Or.inr (by omega)) true true
    refine (h2.mid [] ([σ (p + a)] ++ [σ (p + a + 1)] ++ row (p + a + 2) b) (by simp) rfl).trans ?_
    refine (Same.mid (moves_braid' (p + a)) (row p a) (row (p + a + 2) b)
      (by simp [σ, Nat.add_assoc]) rfl).trans ?_
    exact h1.mid (row p a ++ [σ (p + a)] ++ [σ (p + a + 1)]) [] (by simp [σ])
      (by simp [σ, Nat.add_assoc])

/-! ### A maximum through twists -/

/-- A maximum moves one place to the left through a twist. -/
theorem same_peak_twist {n j : ℕ} (h : j + 3 ≤ n) :
    Same ([Piece.peak (j + 1)] ++ twist n) (twist (n - 2) ++ [.peak j]) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  have e := same_peak_row 0 j b
  simp only [Nat.zero_add] at e
  rwa [twist, twist, show j + 3 + b - 1 = j + 2 + b by omega,
    show j + 3 + b - 2 - 1 = j + b by omega]

/-- A maximum moves to the left through twists. -/
theorem same_peak_slides {n j s : ℕ} (h : j + s + 2 ≤ n) :
    Same ([Piece.peak (j + s)] ++ times s (twist n)) (times s (twist (n - 2)) ++ [.peak j]) := by
  induction s with
  | zero => exact Moves.refl _
  | succ s ih =>
    rw [times_succ s (twist n), times_succ s (twist (n - 2))]
    refine ((same_peak_twist (j := j + s) (n := n) (by omega)).mid [] (times s (twist n))
      (by simp [Nat.add_assoc]) rfl).trans ?_
    exact (ih (by omega)).mid (twist (n - 2)) [] (by simp) (by simp)

/-- A maximum at the left end costs a curl at the first twist. -/
theorem moves_peak_twist_zero {n : ℕ} (hn : 2 ≤ n) :
    Moves ([Piece.peak 0] ++ twist n) ([Piece.peak (n - 2)] ++ negRow 0 (n - 2)) (-1, -3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [twist, show 2 + m - 1 = m + 1 by omega, show 2 + m - 2 = m by omega, row_succ']
  have h := same_peak_negRow 0 m
  simp only [Nat.zero_add] at h ⊢
  exact ((moves_curl_peak 0 true).mid [] (row 1 m) (by simp [σ]) rfl).trans_same h

/-- **A maximum at the left end jumps to the right through two twists.** -/
theorem moves_peak_wrap {n : ℕ} (hn : 2 ≤ n) :
    Moves ([Piece.peak 0] ++ times 2 (twist n)) [.peak (n - 2)] (-2, -6) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e : twist (2 + m) = row 0 m ++ [σ m] := by
    rw [twist, show 2 + m - 1 = m + 1 by omega, row_succ, Nat.zero_add]
  have z := moves_peak_twist_zero hn
  rw [show 2 + m - 2 = m by omega] at z ⊢
  have h1 : Moves ([Piece.peak 0] ++ times 2 (twist (2 + m)))
      ([Piece.peak m] ++ negRow 0 m ++ twist (2 + m)) (-1, -3) :=
    z.mid [] (twist (2 + m)) (by simp [times_succ]) (by simp)
  have h2 : Same ([Piece.peak m] ++ negRow 0 m ++ twist (2 + m)) [.peak m, σ m] :=
    (same_negRow_row 0 m).mid [Piece.peak m] [σ m] (by simp [e]) (by simp)
  exact (h1.trans (h2.trans_moves (moves_curl_peak m true))).of_eq (by simp [curlShift])

/-- **A maximum passes full twists.** -/
theorem moves_peak_cycles {n j : ℕ} (h : j + 2 ≤ n) (c : ℕ) :
    Moves ([Piece.peak j] ++ times (c * n) (twist n))
      (times (c * (n - 2)) (twist (n - 2)) ++ [.peak j]) (-2 * c, -6 * c) := by
  induction c with
  | zero =>
    simp only [Nat.cast_zero, Nat.zero_mul, times_zero, List.append_nil, List.nil_append, mul_zero]
    exact Moves.refl _
  | succ c ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have one : Moves ([Piece.peak j] ++ times (j + 2 + t) (twist (j + 2 + t)))
        (times (j + t) (twist (j + t)) ++ [.peak j]) (-2, -6) := by
      have s1 := same_peak_slides (j := 0) (s := j) (n := j + 2 + t) (by omega)
      have s2 := same_peak_slides (j := j) (s := t) (n := j + 2 + t) (by omega)
      have w := moves_peak_wrap (n := j + 2 + t) (by omega)
      rw [show j + 2 + t - 2 = j + t by omega] at s1 s2 w
      simp only [Nat.zero_add] at s1
      rw [times_add (j + 2) t, times_add j 2, times_add j t]
      refine Same.trans_moves (s1.mid [] (times 2 (twist (j + 2 + t)) ++
          times t (twist (j + 2 + t)))
        (by simp) rfl) ?_
      refine Moves.trans_same (w.mid (times j (twist (j + t))) (times t (twist (j + 2 + t)))
        (by simp) rfl) ?_
      exact s2.mid (times j (twist (j + t))) [] (by simp) (by simp)
    rw [show j + 2 + t - 2 = j + t by omega] at ih ⊢
    rw [Nat.succ_mul, Nat.succ_mul, times_add (c * (j + 2 + t)), times_add (c * (j + t))]
    have a1 : Moves
        ([Piece.peak j] ++ (times (c * (j + 2 + t)) (twist (j + 2 + t)) ++
          times (j + 2 + t) (twist (j + 2 + t))))
        (times (c * (j + t)) (twist (j + t)) ++ [.peak j] ++
          times (j + 2 + t) (twist (j + 2 + t))) (-2 * c, -6 * c) :=
      ih.mid [] (times (j + 2 + t) (twist (j + 2 + t))) (by simp) (by simp)
    have a2 : Moves
        (times (c * (j + t)) (twist (j + t)) ++ [.peak j] ++
          times (j + 2 + t) (twist (j + 2 + t)))
        (times (c * (j + t)) (twist (j + t)) ++ times (j + t) (twist (j + t)) ++ [.peak j])
        (-2, -6) :=
      one.mid (times (c * (j + t)) (twist (j + t))) [] (by simp) (by simp)
    have e : ((-2 * ((c + 1 : ℕ) : ℤ), -6 * ((c + 1 : ℕ) : ℤ)) : ℤ × ℤ) =
        (-2 * (c : ℤ), -6 * (c : ℤ)) + (-2, -6) := by
      refine Prod.ext ?_ ?_ <;> simp <;> ring
    rw [e]
    exact a1.trans a2

/-- **A maximum through a full twist but one row**, away from the last place. -/
theorem moves_peak_partTwist {n i : ℕ} (h : i + 3 ≤ n) :
    Moves ([Piece.peak i] ++ times (n - 1) (twist n))
      (times (n - 2 - 1) (twist (n - 2)) ++ [.peak (i + 1)]) (-2, -6) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have s1 := same_peak_slides (j := 0) (s := i) (n := i + 3 + t) (by omega)
  have s2 := same_peak_slides (j := i + 1) (s := t) (n := i + 3 + t) (by omega)
  have w := moves_peak_wrap (n := i + 3 + t) (by omega)
  simp only [Nat.zero_add, show i + 3 + t - 2 = i + 1 + t by omega] at s1 s2 w ⊢
  rw [show i + 3 + t - 1 = i + (2 + t) by omega, show i + 1 + t - 1 = i + t by omega]
  simp only [times_add i, times_add 2 t]
  refine Same.trans_moves (s1.mid [] (times 2 (twist (i + 3 + t)) ++ times t (twist (i + 3 + t)))
    (by simp) rfl) ?_
  exact Moves.trans_same (w.mid (times i (twist (i + 1 + t))) (times t (twist (i + 3 + t)))
    (by simp) rfl) (s2.mid (times i (twist (i + 1 + t))) [] (by simp) (by simp))

/-- **A maximum through a full twist but one row**, at the last place: it ends on a circle. -/
theorem moves_peak_partTwist_top {n : ℕ} (hn : 2 ≤ n) :
    Moves ([Piece.peak (n - 2)] ++ times (n - 1) (twist n) ++ row 0 (n - 2) ++ [.valley (n - 2)])
      (times (n - 2) (twist (n - 2)) ++ [.peak (n - 2), .valley (n - 2)]) (-1, -3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have s1 := same_peak_slides (j := 0) (s := m) (n := 2 + m) (by omega)
  have z := moves_peak_twist_zero hn
  simp only [Nat.zero_add, show 2 + m - 2 = m by omega] at s1 z ⊢
  rw [show 2 + m - 1 = m + 1 by omega, times_succ']
  refine Same.trans_moves (s1.mid [] (twist (2 + m) ++ row 0 m ++ [.valley m]) (by simp) rfl) ?_
  exact Moves.trans_same (z.mid (times m (twist m)) (row 0 m ++ [.valley m]) (by simp) rfl)
    ((same_negRow_row 0 m).mid (times m (twist m) ++ [.peak m]) [.valley m] (by simp) (by simp))

/-- **A maximum through six full twists but one row**, away from the last place. -/
theorem moves_peak_twists {n i : ℕ} (h : i + 3 ≤ n) :
    Moves ([Piece.peak i] ++ times (6 * n - 1) (twist n))
      (times (6 * (n - 2) - 1) (twist (n - 2)) ++ [.peak (i + 1)]) (-12, -36) := by
  rw [show 6 * n - 1 = 5 * n + (n - 1) by omega,
    show 6 * (n - 2) - 1 = 5 * (n - 2) + (n - 2 - 1) by omega, times_add (5 * n),
    times_add (5 * (n - 2))]
  exact (((moves_peak_cycles (j := i) (n := n) (by omega) 5).mid [] (times (n - 1) (twist n))
    (by simp) rfl).trans ((moves_peak_partTwist h).mid (times (5 * (n - 2)) (twist (n - 2))) []
      (by simp) (by simp))).of_eq (by simp)

/-- **A maximum through six full twists but one row**, at the last place: it ends on a circle. -/
theorem moves_peak_twists_top {n : ℕ} (hn : 2 ≤ n) :
    Moves ([Piece.peak (n - 2)] ++ times (6 * n - 1) (twist n) ++ row 0 (n - 2) ++
        [.valley (n - 2)])
      (times (6 * (n - 2)) (twist (n - 2)) ++ [.peak (n - 2), .valley (n - 2)]) (-11, -33) := by
  rw [show 6 * n - 1 = 5 * n + (n - 1) by omega,
    show 6 * (n - 2) = 5 * (n - 2) + (n - 2) by omega, times_add (5 * n), times_add (5 * (n - 2))]
  exact (((moves_peak_cycles (j := n - 2) (n := n) (by omega) 5).mid []
    (times (n - 1) (twist n) ++ row 0 (n - 2) ++ [.valley (n - 2)]) (by simp) rfl).trans
      ((moves_peak_partTwist_top hn).mid (times (5 * (n - 2)) (twist (n - 2))) []
        (by simp) (by simp))).of_eq (by simp)

end PlatWord

end KhovanovB
