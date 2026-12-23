/-
A maximum slides once round the cabled five-crossing diagram.
-/
import Canon.Lemmas.Khovanov.CableBound.Kink

/-!
# Sliding a maximum round the cable

A maximum at the bottom of a word inserted into the leftmost band of the cable travels through
the crossings of bands, turns round at the maxima and minima of the cable and arrives above the
word, where the cable has two strands less in every band.  The crossing of two bands of different
sizes is `KhovanovB.PlatWord.rect`.

## Main results

* `KhovanovB.PlatWord.same_around`
-/

namespace KhovanovB

namespace PlatWord

/-- A step of the downward passage of a piece, followed by another. -/
theorem Same.fall {x y z : Piece} {A A' B B' : List Piece} (h : Same ([x] ++ A) (A' ++ [y]))
    (h' : Same ([y] ++ B) (B' ++ [z])) : Same ([x] ++ (A ++ B)) (A' ++ B' ++ [z]) :=
  (h.mid [] B (by simp) rfl).trans (h'.mid A' [] (by simp) (by simp))

/-- A step of the upward passage of a piece, after another. -/
theorem Same.rise {x y z : Piece} {A A' B B' : List Piece} (h : Same (A ++ [x]) ([y] ++ A'))
    (h' : Same (B ++ [z]) ([x] ++ B')) : Same (A ++ B ++ [z]) ([y] ++ (A' ++ B')) :=
  (h'.mid A [] (by simp) rfl).trans (h.mid [] B' (by simp) (by simp))

/-- A maximum to the left of a word moves below it, and the word two places to the left. -/
theorem same_peak_shift (i : ℕ) : ∀ w : List Piece,
    Same ([Piece.peak i] ++ w.map (Piece.shift (i + 2))) (w.map (Piece.shift i) ++ [.peak i])
  | [] => Moves.refl _
  | Q :: w => by
    have h : Same [Piece.peak i, Q.shift (i + 2)] [Q.shift i, .peak i] := by
      simpa [Piece.shift, Piece.inSize, Piece.outSize] using same_commute (P := .peak 0) rfl Q i
    exact (h.mid [] (w.map (Piece.shift (i + 2))) rfl rfl).trans
      ((same_peak_shift i w).left [Q.shift i])

/-- A minimum to the left of a word moves above it, and the word two places to the left. -/
theorem same_shift_valley (i : ℕ) : ∀ w : List Piece,
    Same (w.map (Piece.shift (i + 2)) ++ [.valley i]) ([Piece.valley i] ++ w.map (Piece.shift i))
  | [] => Moves.refl _
  | Q :: w => by
    have h : Same [Q.shift (i + 2), Piece.valley i] [.valley i, Q.shift i] := by
      simpa [Piece.shift, Piece.inSize, Piece.outSize] using
        same_commute' (P := .valley 0) rfl Q i
    exact ((same_shift_valley i w).left [Q.shift (i + 2)]).trans
      (h.mid [] (w.map (Piece.shift i)) rfl rfl)

/-- A maximum to the left of a family of pieces that moves with its place. -/
theorem same_peak_past {f : ℕ → List Piece} (hf : ∀ c p, (f p).map (Piece.shift c) = f (c + p))
    {i p q : ℕ} (hi : i ≤ q) (hp : p = q + 2) :
    Same ([Piece.peak i] ++ f p) (f q ++ [.peak i]) := by
  have h := same_peak_shift i (f (q - i))
  rwa [hf, hf, show i + 2 + (q - i) = p by omega, show i + (q - i) = q by omega] at h

/-- A minimum to the left of a family of pieces that moves with its place. -/
theorem same_past_valley {f : ℕ → List Piece} (hf : ∀ c p, (f p).map (Piece.shift c) = f (c + p))
    {i p q : ℕ} (hi : i ≤ q) (hp : p = q + 2) :
    Same (f p ++ [.valley i]) ([Piece.valley i] ++ f q) := by
  have h := same_shift_valley i (f (q - i))
  rwa [hf, hf, show i + 2 + (q - i) = p by omega, show i + (q - i) = q by omega] at h

/-- A maximum to the right of a word between given numbers of strands moves below it. -/
theorem Fits.fall {a b q r : ℕ} {w : List Piece} (h : Fits a w b) (hq : a ≤ q)
    (hr : r + a = q + b) : Same ([Piece.peak q] ++ w) (w ++ [.peak r]) := by
  have h' := h.same_peak (q - a)
  rwa [show a + (q - a) = q by omega, show b + (q - a) = r by omega] at h'

/-- A minimum to the right of a word between given numbers of strands moves above it. -/
theorem Fits.rise {a b q r : ℕ} {w : List Piece} (h : Fits a w b) (hq : b ≤ q)
    (hr : r + b = q + a) : Same (w ++ [.valley q]) ([Piece.valley r] ++ w) := by
  have h' := h.same_valley (q - b)
  rwa [show b + (q - b) = q by omega, show a + (q - b) = r by omega] at h'

/-! ### Crossings of two bands -/

/-- The crossing of a band of `a` strands at the place `p` over a band of `b` strands to the
right of it. -/
def rect (p a b : ℕ) : List Piece :=
  (rows a b).map (Piece.shift p)

@[simp]
theorem rect_zero (p b : ℕ) : rect p 0 b = [] :=
  rfl

theorem rect_succ (p a b : ℕ) : rect p (a + 1) b = rect (p + 1) a b ++ row p b := by
  simp [rect, rows_succ, map_shift_row, List.map_map, Function.comp_def, Piece.shift_shift]

theorem grid_eq_rect (p n : ℕ) : grid p n = rect p n n := by
  simp [grid, rect, rows, List.map_flatten, List.map_map, Function.comp_def, map_shift_row]

theorem map_shift_rect (a b c p : ℕ) : (rect p a b).map (Piece.shift c) = rect (c + p) a b := by
  simp [rect, List.map_map, Function.comp_def, Piece.shift_shift]

theorem rect_add (b c : ℕ) : ∀ d p, rect p (d + c) b = rect (p + d) c b ++ rect p d b := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    intro p
    rw [Nat.add_right_comm, rect_succ, rect_succ, ih, List.append_assoc, Nat.add_assoc,
      Nat.add_comm 1]

theorem fits_rect {s a b : ℕ} : ∀ {p}, p + a + b ≤ s → Fits s (rect p a b) s := by
  induction a with
  | zero => exact fun _ => .nil s
  | succ a ih =>
    intro p h
    rw [rect_succ]
    exact (ih (by omega)).append (fits_row (by omega))

/-- A maximum in the upper left band of a crossing of bands leaves it in the same band. -/
theorem same_peak_rect_left {p a a' b q r : ℕ} (hp : p ≤ q) (hq : q + 2 ≤ p + a)
    (ha : a = a' + 2) (hr : r = q + b) :
    Same ([Piece.peak q] ++ rect p a b) (rect p a' b ++ [.peak r]) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨k, rfl⟩ : ∃ k, a' = j + k := ⟨a' - j, by omega⟩
  subst ha hr
  rw [show j + k + 2 = j + (2 + k) by omega, rect_add b (2 + k) j, rect_add b k 2,
    rect_add b k j]
  have h1 : Same ([Piece.peak (p + j)] ++ rect (p + j + 2) k b)
      (rect (p + j) k b ++ [.peak (p + j)]) :=
    same_peak_past (fun c x => map_shift_rect k b c x) le_rfl rfl
  have h2 : Same ([Piece.peak (p + j)] ++ rect (p + j) 2 b) [.peak (p + j + b)] := by
    simpa [rect_succ] using same_peak_rows (p + j) b
  have h3 : Same ([Piece.peak (p + j + b)] ++ rect p j b) (rect p j b ++ [.peak (p + j + b)]) :=
    (fits_rect le_rfl).fall (le_refl _) rfl
  exact (h1.fall (h2.trans (Moves.refl ([] ++ [Piece.peak (p + j + b)])))).fall h3 |>.mid [] []
    (by simp) (by simp)

/-- A maximum in the upper right band of a crossing of bands leaves it in the same band. -/
theorem same_peak_rect_right {a b b' q r : ℕ} : ∀ {p}, p + a ≤ q → q + 2 ≤ p + a + b →
    b = b' + 2 → q = r + a → Same ([Piece.peak q] ++ rect p a b) (rect p a b' ++ [.peak r]) := by
  induction a generalizing r with
  | zero => rintro p - - - rfl; exact Moves.refl _
  | succ a ih =>
    intro p h1 h2 h3 h4
    rw [rect_succ, rect_succ]
    refine Same.fall (ih (r := r + 1) (by omega) (by omega) h3 (by omega)) ?_
    obtain ⟨j, rfl⟩ : ∃ j, r = p + j := ⟨r - p, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, b' = j + k := ⟨b' - j, by omega⟩
    rw [h3, show j + k + 2 = j + 2 + k by omega]
    exact same_peak_row p j k

/-- A minimum in the lower left band of a crossing of bands leaves it in the same band. -/
theorem same_rect_valley_left {a b b' q r : ℕ} : ∀ {p}, p ≤ q → q + 2 ≤ p + b →
    b = b' + 2 → r = q + a →
      Same (rect p a b ++ [.valley q]) ([Piece.valley r] ++ rect p a b') := by
  induction a generalizing q with
  | zero => rintro p - - - rfl; exact Moves.refl _
  | succ a ih =>
    intro p h1 h2 h3 h4
    rw [rect_succ, rect_succ]
    refine Same.rise (ih (q := q + 1) (by omega) (by omega) h3 (by omega)) ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨k, rfl⟩ : ∃ k, b' = j + k := ⟨b' - j, by omega⟩
    rw [h3, show j + k + 2 = j + 2 + k by omega]
    exact same_row_valley p j k

/-- A minimum in the lower right band of a crossing of bands leaves it in the same band. -/
theorem same_rect_valley_right {p a a' b q r : ℕ} (hp : p + b ≤ q) (hq : q + 2 ≤ p + a + b)
    (ha : a = a' + 2) (hr : q = r + b) :
    Same (rect p a b ++ [.valley q]) ([Piece.valley r] ++ rect p a' b) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = p + j := ⟨r - p, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, a' = j + k := ⟨a' - j, by omega⟩
  subst ha hr
  rw [show j + k + 2 = j + (2 + k) by omega, rect_add b (2 + k) j, rect_add b k 2,
    rect_add b k j]
  have h1 : Same (rect p j b ++ [.valley (p + j + b)]) ([Piece.valley (p + j + b)] ++ rect p j b) :=
    (fits_rect le_rfl).rise (le_refl _) rfl
  have h2 : Same (rect (p + j) 2 b ++ [.valley (p + j + b)]) [.valley (p + j)] := by
    simpa [rect_succ] using same_rows_valley (p + j) b
  have h3 : Same (rect (p + j + 2) k b ++ [.valley (p + j)])
      ([Piece.valley (p + j)] ++ rect (p + j) k b) :=
    same_past_valley (fun c x => map_shift_rect k b c x) le_rfl rfl
  exact (h3.rise (h2.trans (Moves.refl ([Piece.valley (p + j)] ++ [])))).rise h1 |>.mid [] []
    (by simp) (by simp)

/-! ### Bands of maxima and minima -/

theorem peaks_add (p a b : ℕ) : peaks p (a + b) = peaks p a ++ peaks (p + a) b := by
  simp [peaks, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

theorem valleys_succ' (p a : ℕ) : valleys p (a + 1) = valleys (p + 1) a ++ [.valley p] := by
  rw [valleys, valleys, List.range_succ, List.map_append]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    congr 1
    omega
  · simp

theorem valleys_add (c : ℕ) : ∀ d p, valleys p (d + c) = valleys (p + d) c ++ valleys p d := by
  intro d
  induction d with
  | zero => simp [valleys]
  | succ d ih =>
    intro p
    rw [Nat.add_right_comm, valleys_succ', valleys_succ', ih, List.append_assoc, Nat.add_assoc,
      Nat.add_comm 1]

theorem map_shift_peaks (a c p : ℕ) : (peaks p a).map (Piece.shift c) = peaks (c + p) a := by
  simp [peaks, List.map_map, Function.comp_def, Piece.shift, Nat.add_assoc]

theorem map_shift_valleys (a c p : ℕ) : (valleys p a).map (Piece.shift c) = valleys (c + p) a := by
  simp [valleys, List.map_map, Function.comp_def, Piece.shift, Nat.add_assoc]

theorem fits_peaks {s p a : ℕ} (h : p ≤ s) : Fits s (peaks p a) (s + 2 * a) := by
  induction a generalizing s p with
  | zero => exact .nil s
  | succ a ih =>
    rw [Nat.add_comm a, peaks_add]
    exact .peak (by simpa [peaks] using h) (by
      simpa [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (s := s + 2) (p := p + 1) (by omega))

theorem fits_valleys {s a : ℕ} : ∀ {p}, p ≤ s → Fits (s + 2 * a) (valleys p a) s := by
  induction a generalizing s with
  | zero => exact fun _ => .nil s
  | succ a ih =>
    intro p h
    rw [valleys_succ', show s + 2 * (a + 1) = s + 2 + 2 * a by omega]
    exact (ih (by omega)).append (.valley h (.nil s))

/-- A maximum in the left band over minima turns into a minimum above them. -/
theorem same_peak_valleys_left {p a a' q r : ℕ} (hp : p ≤ q) (hq : q + 2 ≤ p + a)
    (ha : a = a' + 2) (hr : r + q = 2 * p + 2 * a') :
    Same ([Piece.peak q] ++ valleys p a) ([Piece.valley r] ++ valleys p a') := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨k, rfl⟩ : ∃ k, a' = j + k := ⟨a' - j, by omega⟩
  obtain rfl : r = p + j + 2 * k := by omega
  subst ha
  rw [show j + k + 2 = j + (2 + k) by omega, valleys_add (2 + k) j, valleys_add k 2,
    valleys_add k j]
  have h1 : Same ([Piece.peak (p + j)] ++ valleys (p + j + 2) k)
      (valleys (p + j) k ++ [.peak (p + j)]) :=
    same_peak_past (fun c x => map_shift_valleys k c x) le_rfl rfl
  have h2 : Same ([Piece.peak (p + j)] ++ valleys (p + j) 2) [.valley (p + j)] := by
    simpa [valleys, List.range_succ, Nat.add_assoc] using (same_zigzag_left (p + j)).right
      [.valley (p + j)]
  have h3 : Same (valleys (p + j) k ++ [.valley (p + j)])
      ([Piece.valley (p + j + 2 * k)] ++ valleys (p + j) k) :=
    (fits_valleys le_rfl).rise le_rfl (by omega)
  refine (h1.mid [] (valleys (p + j) 2 ++ valleys p j) (by simp) rfl).trans ?_
  refine (h2.mid (valleys (p + j) k) (valleys p j) (by simp) rfl).trans ?_
  exact h3.mid [] (valleys p j) (by simp) (by simp)

/-- A maximum in the right band over minima turns into a minimum above them. -/
theorem same_peak_valleys_right {p a a' q r : ℕ} (hp : p + a ≤ q) (hq : q + 2 ≤ p + 2 * a)
    (ha : a = a' + 2) (hr : r + q = 2 * p + 2 * a' + 2) :
    Same ([Piece.peak q] ++ valleys p a) ([Piece.valley r] ++ valleys p a') := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨k, rfl⟩ : ∃ k, a' = k + j := ⟨a' - j, by omega⟩
  obtain rfl : r = p + k := by omega
  subst ha
  rw [show k + j + 2 = k + (2 + j) by omega, valleys_add (2 + j) k, valleys_add j 2,
    valleys_add j k, show p + (k + (2 + j)) + j = p + k + 2 + 2 * j by omega]
  have h1 : Same ([Piece.peak (p + k + 2 + 2 * j)] ++ valleys (p + k + 2) j)
      (valleys (p + k + 2) j ++ [.peak (p + k + 2)]) :=
    (fits_valleys le_rfl).fall le_rfl (by omega)
  have h2 : Same ([Piece.peak (p + k + 2)] ++ valleys (p + k) 2) [.valley (p + k)] := by
    simpa [valleys, List.range_succ, Nat.add_assoc] using (same_zigzag_right (p + k + 1)).right
      [.valley (p + k)]
  have h3 : Same (valleys (p + k + 2) j ++ [.valley (p + k)])
      ([Piece.valley (p + k)] ++ valleys (p + k) j) :=
    same_past_valley (fun c x => map_shift_valleys j c x) le_rfl rfl
  refine (h1.mid [] (valleys (p + k) 2 ++ valleys p k) (by simp) rfl).trans ?_
  refine (h2.mid (valleys (p + k + 2) j) (valleys p k) (by simp) rfl).trans ?_
  exact h3.mid [] (valleys p k) (by simp) (by simp)

/-- A minimum in the left band under maxima turns into a maximum below them. -/
theorem same_peaks_valley_left {p a a' q r : ℕ} (hp : p ≤ q) (hq : q + 2 ≤ p + a)
    (ha : a = a' + 2) (hr : r + q = 2 * p + 2 * a') :
    Same (peaks p a ++ [.valley q]) (peaks p a' ++ [.peak r]) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨k, rfl⟩ : ∃ k, a' = j + k := ⟨a' - j, by omega⟩
  obtain rfl : r = p + j + 2 * k := by omega
  subst ha
  rw [show j + k + 2 = j + (2 + k) by omega, peaks_add p j, peaks_add (p + j) 2,
    peaks_add p j k]
  have h1 : Same (peaks (p + j + 2) k ++ [.valley (p + j)])
      ([Piece.valley (p + j)] ++ peaks (p + j) k) :=
    same_past_valley (fun c x => map_shift_peaks k c x) le_rfl rfl
  have h2 : Same (peaks (p + j) 2 ++ [.valley (p + j)]) [.peak (p + j)] := by
    simpa [peaks, List.range_succ] using (same_zigzag_right (p + j)).left [Piece.peak (p + j)]
  have h3 : Same ([Piece.peak (p + j)] ++ peaks (p + j) k)
      (peaks (p + j) k ++ [.peak (p + j + 2 * k)]) :=
    (fits_peaks le_rfl).fall le_rfl (by omega)
  refine (h1.mid (peaks p j ++ peaks (p + j) 2) [] (by simp) rfl).trans ?_
  refine (h2.mid (peaks p j) (peaks (p + j) k) (by simp) rfl).trans ?_
  exact h3.mid (peaks p j) [] (by simp) (by simp)

/-- A minimum in the right band under maxima turns into a maximum below them. -/
theorem same_peaks_valley_right {p a a' q r : ℕ} (hp : p + a ≤ q) (hq : q + 2 ≤ p + 2 * a)
    (ha : a = a' + 2) (hr : r + q = 2 * p + 2 * a' + 2) :
    Same (peaks p a ++ [.valley q]) (peaks p a' ++ [.peak r]) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨k, rfl⟩ : ∃ k, a' = k + j := ⟨a' - j, by omega⟩
  obtain rfl : r = p + k := by omega
  subst ha
  rw [show k + j + 2 = k + (2 + j) by omega, peaks_add p k, peaks_add (p + k) 2,
    peaks_add p k j, show p + (k + (2 + j)) + j = p + k + 2 + 2 * j by omega]
  have h1 : Same (peaks (p + k + 2) j ++ [.valley (p + k + 2 + 2 * j)])
      ([Piece.valley (p + k + 2)] ++ peaks (p + k + 2) j) :=
    (fits_peaks le_rfl).rise le_rfl (by omega)
  have h2 : Same (peaks (p + k) 2 ++ [.valley (p + k + 2)]) [.peak (p + k)] := by
    simpa [peaks, List.range_succ] using (same_zigzag_left (p + k + 1)).left [Piece.peak (p + k)]
  have h3 : Same ([Piece.peak (p + k)] ++ peaks (p + k + 2) j)
      (peaks (p + k) j ++ [.peak (p + k)]) :=
    same_peak_past (fun c x => map_shift_peaks j c x) le_rfl rfl
  refine (h1.mid (peaks p k ++ peaks (p + k) 2) [] (by simp) rfl).trans ?_
  refine (h2.mid (peaks p k) (peaks (p + k + 2) j) (by simp) rfl).trans ?_
  exact h3.mid (peaks p k) [] (by simp) (by simp)

/-! ### The journey -/

section journey

variable {n m j k : ℕ} {w : List Piece}

/-- The maximum falls to the middle minima. -/
theorem same_fall_first (hn : n = j + 2 + k) (hm : n = m + 2) :
    Same ([Piece.peak j] ++ (rect 0 n n ++ rect (2 * n) n n ++ rect (4 * n) n n ++
        rect (4 * n) n n ++ rect (4 * n) n n ++ valleys (3 * n) n))
      (rect 0 m n ++ rect (2 * n - 2) n n ++ rect (4 * n - 2) n n ++ rect (4 * n - 2) n n ++
        rect (4 * n - 2) n n ++ valleys (3 * n - 2) n ++ [Piece.peak (n + j)]) := by
  refine .fall (.fall (.fall (.fall (.fall
    (same_peak_rect_left (r := n + j) ?_ ?_ ?_ ?_)
    (same_peak_past (fun c p => map_shift_rect n n c p) ?_ ?_))
    (same_peak_past (fun c p => map_shift_rect n n c p) ?_ ?_))
    (same_peak_past (fun c p => map_shift_rect n n c p) ?_ ?_))
    (same_peak_past (fun c p => map_shift_rect n n c p) ?_ ?_))
    (same_peak_past (fun c p => map_shift_valleys n c p) ?_ ?_)
  all_goals omega

/-- The minimum rises from there to the right maxima. -/
theorem same_rise_first (hn : n = j + 2 + k) (hm : n = m + 2) (hw : Fits n w m) :
    Same (w ++ rect 0 m n ++ rect (2 * n - 2) n n ++ rect (4 * n - 2) n n ++
        rect (4 * n - 2) n n ++ rect (4 * n - 2) n n ++ valleys (3 * n - 2) n ++
        [Piece.valley (3 * n - 4 - j)])
      ([Piece.valley (3 * n + k)] ++ (w ++ rect 0 m n ++ rect (2 * n - 2) n m ++
        rect (4 * n - 4) n n ++ rect (4 * n - 4) n n ++ rect (4 * n - 4) n n ++
        valleys (3 * n - 4) n)) := by
  refine .rise (.rise (.rise (.rise (.rise (.rise (hw.rise (q := 3 * n - 2 + k) ?_ ?_)
    ((fits_rect (s := 2 * n - 2) ?_).rise (q := 3 * n - 2 + k) ?_ ?_))
    (same_rect_valley_left (q := 3 * n - 4 - j) ?_ ?_ ?_ ?_))
    (same_past_valley (fun c p => map_shift_rect n n c p) ?_ ?_))
    (same_past_valley (fun c p => map_shift_rect n n c p) ?_ ?_))
    (same_past_valley (fun c p => map_shift_rect n n c p) ?_ ?_))
    (same_past_valley (fun c p => map_shift_valleys n c p) ?_ ?_)
  all_goals omega

/-- The maximum falls from there to the left minima. -/
theorem same_fall_second (hn : n = j + 2 + k) (hm : n = m + 2) (hw : Fits n w m) :
    Same ([Piece.peak (4 * n - 2 + j)] ++ (w ++ rect 0 m n ++ rect (2 * n - 2) n m ++
        rect (4 * n - 4) n n ++ rect (4 * n - 4) n n ++ rect (4 * n - 4) n n ++
        valleys (3 * n - 4) n ++ valleys n m))
      (w ++ rect 0 m n ++ rect (2 * n - 2) n m ++ rect (4 * n - 4) m n ++
        rect (4 * n - 4) n m ++ rect (4 * n - 4) m n ++
        valleys (3 * n - 4) n ++ valleys n m ++ [Piece.peak (n + j)]) := by
  refine .fall (.fall (.fall (.fall (.fall (.fall (.fall
    (hw.fall (r := 4 * n - 4 + j) ?_ ?_)
    ((fits_rect (s := 2 * n - 2) ?_).fall (r := 4 * n - 4 + j) ?_ ?_))
    ((fits_rect (s := 4 * n - 4) ?_).fall (r := 4 * n - 4 + j) ?_ ?_))
    (same_peak_rect_left (r := 5 * n - 4 + j) ?_ ?_ ?_ ?_))
    (same_peak_rect_right (r := 4 * n - 4 + j) ?_ ?_ ?_ ?_))
    (same_peak_rect_left (r := 5 * n - 4 + j) ?_ ?_ ?_ ?_))
    ((fits_valleys (s := 3 * n - 4) le_rfl).fall (r := 3 * n - 4 + j) ?_ ?_))
    ((fits_valleys (s := n) le_rfl).fall ?_ ?_)
  all_goals omega

/-- The minimum rises from there to the middle maxima. -/
theorem same_rise_second (hn : n = j + 2 + k) (hm : n = m + 2) (hw : Fits n w m) :
    Same (peaks (3 * n) m ++ w ++ rect 0 m n ++ rect (2 * n - 2) n m ++
        rect (4 * n - 4) m n ++ rect (4 * n - 4) n m ++ rect (4 * n - 4) m n ++
        valleys (3 * n - 4) n ++ valleys n m ++ [Piece.valley k])
      ([Piece.valley (n + k)] ++ (peaks (3 * n - 2) m ++ w ++ rect 0 m m ++
        rect (2 * n - 4) n m ++ rect (4 * n - 6) m n ++ rect (4 * n - 6) n m ++
        rect (4 * n - 6) m n ++ valleys (3 * n - 6) n ++ valleys m m)) := by
  refine .rise (.rise (.rise (.rise (.rise (.rise (.rise (.rise
    (same_past_valley (fun c p => map_shift_peaks m c p) ?_ ?_)
    (hw.rise (q := m + k) ?_ ?_)) (same_rect_valley_left (q := k) ?_ ?_ ?_ ?_))
    (same_past_valley (fun c p => map_shift_rect n m c p) ?_ ?_))
    (same_past_valley (fun c p => map_shift_rect m n c p) ?_ ?_))
    (same_past_valley (fun c p => map_shift_rect n m c p) ?_ ?_))
    (same_past_valley (fun c p => map_shift_rect m n c p) ?_ ?_))
    (same_past_valley (fun c p => map_shift_valleys n c p) ?_ ?_))
    (same_past_valley (fun c p => map_shift_valleys m c p) ?_ ?_)
  all_goals omega

/-- The maximum falls from there to the right minima. -/
theorem same_fall_third (hn : n = j + 2 + k) (hm : n = m + 2) (hw : Fits n w m) :
    Same ([Piece.peak (2 * n - 2 + j)] ++ (peaks (3 * n - 2) m ++ w ++ rect 0 m m ++
        rect (2 * n - 4) n m ++ rect (4 * n - 6) m n ++ rect (4 * n - 6) n m ++
        rect (4 * n - 6) m n))
      (peaks (3 * n - 4) m ++ w ++ rect 0 m m ++ rect (2 * n - 4) m m ++ rect (4 * n - 8) m n ++
        rect (4 * n - 8) n m ++ rect (4 * n - 8) m n ++ [Piece.peak (3 * n - 6 + j)]) := by
  refine .fall (.fall (.fall (.fall (.fall (.fall
    (same_peak_past (fun c p => map_shift_peaks m c p) ?_ ?_)
    (hw.fall (r := 2 * n - 4 + j) ?_ ?_))
    ((fits_rect (s := 2 * n - 4) ?_).fall (r := 2 * n - 4 + j) ?_ ?_))
    (same_peak_rect_left (r := 3 * n - 6 + j) ?_ ?_ ?_ ?_))
    (same_peak_past (fun c p => map_shift_rect m n c p) ?_ ?_))
    (same_peak_past (fun c p => map_shift_rect n m c p) ?_ ?_))
    (same_peak_past (fun c p => map_shift_rect m n c p) ?_ ?_)
  all_goals omega

/-- The minimum rises from there to the left maxima. -/
theorem same_rise_third (hn : n = j + 2 + k) (hm : n = m + 2) (hw : Fits n w m) :
    Same (peaks n m ++ peaks (3 * n - 4) m ++ w ++ rect 0 m m ++ rect (2 * n - 4) m m ++
        rect (4 * n - 8) m n ++ rect (4 * n - 8) n m ++ rect (4 * n - 8) m n ++
        [Piece.valley (5 * n - 10 - j)])
      ([Piece.valley (n + k)] ++ (peaks n m ++ peaks (3 * n - 4) m ++ w ++ rect 0 m m ++
        rect (2 * n - 4) m m ++ rect (4 * n - 8) m m ++ rect (4 * n - 8) m m ++
        rect (4 * n - 8) m m)) := by
  refine .rise (.rise (.rise (.rise (.rise (.rise (.rise
    ((fits_peaks (s := n) le_rfl).rise (q := 3 * n - 4 + k) ?_ ?_)
    ((fits_peaks (s := 3 * n - 4) le_rfl).rise (q := 5 * n - 8 + k) ?_ ?_))
    (hw.rise (q := 5 * n - 10 + k) ?_ ?_))
    ((fits_rect (s := 2 * m) ?_).rise (q := 5 * n - 10 + k) ?_ ?_))
    ((fits_rect (s := 4 * n - 8) ?_).rise (q := 5 * n - 10 + k) ?_ ?_))
    (same_rect_valley_left (q := 4 * n - 8 + k) ?_ ?_ ?_ ?_))
    (same_rect_valley_right (q := 5 * n - 10 + k) ?_ ?_ ?_ ?_))
    (same_rect_valley_left ?_ ?_ ?_ ?_)
  all_goals omega

end journey

/-- **A maximum slides once round the cabled diagram.** -/
theorem same_around {n j : ℕ} {w : List Piece} (hj : j + 2 ≤ n) (hw : Fits n w (n - 2)) :
    Same (around n (w ++ [.peak j])) (around (n - 2) ([Piece.peak j] ++ w)) := by
  obtain ⟨k, hn⟩ : ∃ k, n = j + 2 + k := Nat.exists_eq_add_of_le hj
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show n - 2 = m by omega] at hw ⊢
  have z1 : Same ([Piece.peak (n + j)] ++ valleys n n)
      ([Piece.valley (3 * n - 4 - j)] ++ valleys n m) :=
    same_peak_valleys_left (by omega) (by omega) hm (by omega)
  have z2 : Same (peaks (3 * n) n ++ [.valley (3 * n + k)])
      (peaks (3 * n) m ++ [.peak (4 * n - 2 + j)]) :=
    same_peaks_valley_left (by omega) (by omega) hm (by omega)
  have z3 : Same ([Piece.peak (n + j)] ++ valleys 0 n) ([Piece.valley k] ++ valleys 0 m) :=
    same_peak_valleys_right (by omega) (by omega) hm (by omega)
  have z4 : Same (peaks n n ++ [.valley (n + k)]) (peaks n m ++ [.peak (2 * n - 2 + j)]) :=
    same_peaks_valley_left (by omega) (by omega) hm (by omega)
  have z5 : Same ([Piece.peak (3 * n - 6 + j)] ++ valleys (3 * n - 6) n)
      ([Piece.valley (5 * n - 10 - j)] ++ valleys (3 * n - 6) m) :=
    same_peak_valleys_left (by omega) (by omega) hm (by omega)
  have z6 : Same (peaks 0 n ++ [.valley (n + k)]) (peaks 0 m ++ [.peak j]) :=
    same_peaks_valley_right (by omega) (by omega) hm (by omega)
  have z7 : Same ([Piece.peak j] ++ (peaks n m ++ peaks (3 * n - 4) m))
      (peaks m m ++ peaks (3 * n - 6) m ++ [.peak j]) :=
    (same_peak_past (fun c p => map_shift_peaks m c p) (by omega) (by omega)).fall
      (same_peak_past (fun c p => map_shift_peaks m c p) (by omega) (by omega))
  have ht : ∀ X : List Piece, times 3 X = X ++ X ++ X := fun X => by simp [times, List.replicate]
  simp only [around, top, bottom, ht, grid_eq_rect]
  refine ((same_fall_first hn hm).mid (peaks 0 n ++ peaks n n ++ peaks (3 * n) n ++ w)
    (valleys n n ++ valleys 0 n) (by simp) rfl).trans ?_
  refine (z1.mid (peaks 0 n ++ peaks n n ++ peaks (3 * n) n ++ w ++ (rect 0 m n ++
    rect (2 * n - 2) n n ++ rect (4 * n - 2) n n ++ rect (4 * n - 2) n n ++
    rect (4 * n - 2) n n ++ valleys (3 * n - 2) n)) (valleys 0 n) (by simp) rfl).trans ?_
  refine ((same_rise_first hn hm hw).mid (peaks 0 n ++ peaks n n ++ peaks (3 * n) n)
    (valleys n m ++ valleys 0 n) (by simp) rfl).trans ?_
  refine (z2.mid (peaks 0 n ++ peaks n n) (w ++ rect 0 m n ++ rect (2 * n - 2) n m ++
    rect (4 * n - 4) n n ++ rect (4 * n - 4) n n ++ rect (4 * n - 4) n n ++
    valleys (3 * n - 4) n ++ valleys n m ++ valleys 0 n) (by simp) rfl).trans ?_
  refine ((same_fall_second hn hm hw).mid (peaks 0 n ++ peaks n n ++ peaks (3 * n) m)
    (valleys 0 n) (by simp) rfl).trans ?_
  refine (z3.mid (peaks 0 n ++ peaks n n ++ peaks (3 * n) m ++ (w ++ rect 0 m n ++
    rect (2 * n - 2) n m ++ rect (4 * n - 4) m n ++ rect (4 * n - 4) n m ++
    rect (4 * n - 4) m n ++ valleys (3 * n - 4) n ++ valleys n m)) [] (by simp) rfl).trans ?_
  refine ((same_rise_second hn hm hw).mid (peaks 0 n ++ peaks n n) (valleys 0 m)
    (by simp) rfl).trans ?_
  refine (z4.mid (peaks 0 n) (peaks (3 * n - 2) m ++ w ++ rect 0 m m ++
    rect (2 * n - 4) n m ++ rect (4 * n - 6) m n ++ rect (4 * n - 6) n m ++
    rect (4 * n - 6) m n ++ valleys (3 * n - 6) n ++ valleys m m ++ valleys 0 m)
    (by simp) rfl).trans ?_
  refine ((same_fall_third hn hm hw).mid (peaks 0 n ++ peaks n m)
    (valleys (3 * n - 6) n ++ valleys m m ++ valleys 0 m) (by simp) rfl).trans ?_
  refine (z5.mid (peaks 0 n ++ peaks n m ++ (peaks (3 * n - 4) m ++ w ++ rect 0 m m ++
    rect (2 * n - 4) m m ++ rect (4 * n - 8) m n ++ rect (4 * n - 8) n m ++
    rect (4 * n - 8) m n)) (valleys m m ++ valleys 0 m) (by simp) rfl).trans ?_
  refine ((same_rise_third hn hm hw).mid (peaks 0 n)
    (valleys (3 * n - 6) m ++ valleys m m ++ valleys 0 m) (by simp) rfl).trans ?_
  refine (z6.mid [] (peaks n m ++ peaks (3 * n - 4) m ++ w ++ rect 0 m m ++
    rect (2 * n - 4) m m ++ rect (4 * n - 8) m m ++ rect (4 * n - 8) m m ++
    rect (4 * n - 8) m m ++ valleys (3 * n - 6) m ++ valleys m m ++ valleys 0 m)
    (by simp) rfl).trans ?_
  refine (z7.mid (peaks 0 m) (w ++ rect 0 m m ++
    rect (2 * n - 4) m m ++ rect (4 * n - 8) m m ++ rect (4 * n - 8) m m ++
    rect (4 * n - 8) m m ++ valleys (3 * n - 6) m ++ valleys m m ++ valleys 0 m)
    (by simp) rfl).trans ?_
  rw [show 3 * n - 6 = 3 * m by omega, show 2 * n - 4 = 2 * m by omega,
    show 4 * n - 8 = 4 * m by omega]
  simp only [List.append_assoc]
  exact Moves.refl _

end PlatWord

end KhovanovB
