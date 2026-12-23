/-
Readings of the cables of the pieces of a word in Morse position.
-/
import Canon.Lemmas.Khovanov.CableBound.CableWord
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Abel

/-!
# Readings of cabled pieces

A band of `n` neighbouring strands is named from the left by a function on the places of the
band.  A crossing of two bands is read as a grid: the name `U a b` is that of the left strand with
the number `a`, counted from the right, after it has crossed `b` strands, and `V b a` that of the
right strand with the number `b`, counted from the left, after `a` strands have crossed it.

## Main definitions and results

* `KhovanovB.PlatWord.band`: the names in a band.
* `KhovanovB.PlatWord.reads_peaks`, `KhovanovB.PlatWord.reads_valleys`: nested maxima and minima.
* `KhovanovB.PlatWord.reads_grid`: the crossing of two bands.
-/

namespace KhovanovB

namespace PlatWord

variable {β γ : Type*}

/-- The names in a band of `n` strands, from the left. -/
def band (n : ℕ) (x : ℕ → β) : List β := (List.range n).map x

@[simp]
theorem length_band (n : ℕ) (x : ℕ → β) : (band n x).length = n := by simp [band]

theorem band_succ (n : ℕ) (x : ℕ → β) : band (n + 1) x = band n x ++ [x n] := by
  simp [band, List.range_succ]

theorem band_succ' (n : ℕ) (x : ℕ → β) : band (n + 1) x = x 0 :: band n (fun p => x (p + 1)) := by
  simp [band, List.range_succ_eq_map, Function.comp_def]

theorem band_congr {n : ℕ} {x y : ℕ → β} (h : ∀ p < n, x p = y p) : band n x = band n y :=
  List.map_congr_left fun p hp => h p (List.mem_range.1 hp)

theorem map_band (f : β → γ) (n : ℕ) (x : ℕ → β) : (band n x).map f = band n fun p => f (x p) := by
  simp [band, Function.comp_def]

theorem mem_band {n p : ℕ} {x : ℕ → β} (hp : p < n) : x p ∈ band n x :=
  List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩

/-- The new names in a row of crossings. -/
def rowNames (k : ℕ) (u v : ℕ → β) : List β := (List.range k).flatMap fun b => [v b, u (b + 1)]

/-- The crossings of a row: the strand `u` crosses the strands `y`, which become `v`. -/
def rowCode (o : Bool) (k : ℕ) (u y v : ℕ → β) : Multiset (Quad β) :=
  ∑ b ∈ Finset.range k, {quadOf (o ^^ b.bodd) true (u b) (y b) (v b) (u (b + 1))}

theorem row_zero_succ (k : ℕ) : row 0 (k + 1) = σ 0 :: (row 0 k).map (Piece.shift 1) := by
  simp [row, σ, Piece.shift, List.range_succ_eq_map, Function.comp_def, Nat.add_comm 1]

/-- **A row of crossings**: one strand crosses `k` strands. -/
theorem reads_row : ∀ (k : ℕ) {o : Bool} {u₀ : β} {y : ℕ → β} {B N : List β}
    {C : Multiset (Quad β)} {m : List β},
    Reads o (row 0 k) (u₀ :: (band k y ++ B)) N C m ↔ ∃ u v : ℕ → β, u 0 = u₀ ∧
      N = rowNames k u v ∧ C = rowCode o k u y v ∧ m = band k v ++ u k :: B := by
  intro k
  induction k with
  | zero =>
    intro o u₀ y B N C m
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨fun _ => u₀, y, rfl, rfl, by simp [rowCode], rfl⟩
    · rintro ⟨u, v, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, by simp [rowCode], rfl⟩
  | succ k ih =>
    intro o u₀ y B N C m
    rw [row_zero_succ, band_succ', List.cons_append]
    constructor
    · rintro ⟨N₁, C₁, j, N₂, C₂, hs, hr, rfl, rfl⟩
      obtain ⟨a, b, c, d, B', e, rfl, rfl, rfl⟩ := step_cross_zero.1 hs
      simp only [List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨m', rfl, hm⟩ := (reads_shift 1 (A := [c]) rfl).1 hr
      obtain ⟨u, v, rfl, rfl, rfl, rfl⟩ := ih.1 hm
      refine ⟨fun | 0 => u₀ | j + 1 => u j, fun | 0 => c | j + 1 => v j, rfl, ?_, ?_, ?_⟩
      · simp [rowNames, List.range_succ_eq_map, List.flatMap_map]
      · rw [rowCode, rowCode, Finset.sum_range_succ', add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun b _ => ?_
          simp [Nat.bodd_succ]
        · simp
      · simp [band_succ']
    · rintro ⟨u, v, rfl, rfl, rfl, rfl⟩
      refine ⟨[v 0, u 1], _, v 0 :: u 1 :: (band k (fun p => y (p + 1)) ++ B),
        rowNames k (fun j => u (j + 1)) (fun j => v (j + 1)), _,
        step_cross_zero.2 ⟨_, _, _, _, _, rfl, rfl, rfl, rfl⟩,
        (reads_shift 1 (A := [v 0]) rfl).2 ⟨band k (fun j => v (j + 1)) ++ u (k + 1) :: B,
          by simp [band_succ'], ih.2 ⟨fun j => u (j + 1), fun j => v (j + 1),
          rfl, rfl, rfl, rfl⟩⟩, ?_, ?_⟩
      · simp [rowNames, List.range_succ_eq_map, List.flatMap_map]
      · rw [rowCode, rowCode, Finset.sum_range_succ', add_comm]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun b _ => ?_
          simp [Nat.bodd_succ]

theorem rows_succ_left (m n : ℕ) :
    rows (m + 1) n = (row 0 n).map (Piece.shift m) ++ rows m n := by
  simp only [rows, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
  rw [map_shift_row, Nat.add_zero]
  congr 2
  refine List.map_congr_left fun a _ => ?_
  simp [Nat.sub_sub, Nat.add_comm 1]

/-- The new names in a grid. -/
def gridNames (m n : ℕ) (U V : ℕ → ℕ → β) : List β :=
  (List.range m).flatMap fun a => rowNames n (U a) fun b => V b (a + 1)

/-- The crossings of a grid; `o` says whether the leftmost strand is in an odd place. -/
def gridCode (o : Bool) (m n : ℕ) (U V : ℕ → ℕ → β) : Multiset (Quad β) :=
  ∑ a ∈ Finset.range m,
    rowCode (o ^^ (m - 1 - a).bodd) n (U a) (fun b => V b a) fun b => V b (a + 1)

theorem rowCode_congr_left {o : Bool} {k : ℕ} {u y y' v : ℕ → β} (h : ∀ b < k, y b = y' b) :
    rowCode o k u y v = rowCode o k u y' v :=
  Finset.sum_congr rfl fun b hb => by rw [h b (Finset.mem_range.1 hb)]

/-- `m` strands cross `n` strands. -/
theorem reads_rows (n : ℕ) : ∀ (m : ℕ) {o : Bool} {x y : ℕ → β} {B N : List β}
    {C : Multiset (Quad β)} {M : List β},
    Reads o (rows m n) (band m x ++ (band n y ++ B)) N C M ↔ ∃ U V : ℕ → ℕ → β,
      (∀ a < m, U a 0 = x (m - 1 - a)) ∧ (∀ b < n, V b 0 = y b) ∧ N = gridNames m n U V ∧
        C = gridCode o m n U V ∧
        M = band n (fun b => V b m) ++ (band m (fun p => U (m - 1 - p) n) ++ B) := by
  intro m
  induction m with
  | zero =>
    intro o x y B N C M
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨fun _ _ => x 0, fun b _ => y b, fun a ha => absurd ha (Nat.not_lt_zero a),
        fun b _ => rfl, rfl, rfl, rfl⟩
    · rintro ⟨U, V, -, hV, rfl, rfl, rfl⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [band_congr hV]
      rfl
  | succ m ih =>
    intro o x y B N C M
    rw [rows_succ_left, band_succ, List.append_assoc, List.singleton_append, reads_append]
    constructor
    · rintro ⟨N₁, C₁, j, N₂, C₂, h1, h2, rfl, rfl⟩
      obtain ⟨j', rfl, hj⟩ := (reads_shift m (length_band m x)).1 h1
      obtain ⟨u, v, hu, rfl, rfl, rfl⟩ := (reads_row n).1 hj
      obtain ⟨U, V, hU, hV, rfl, rfl, rfl⟩ := ih.1 h2
      refine ⟨fun | 0 => u | a + 1 => U a, fun b => fun | 0 => y b | a + 1 => V b a,
        fun a ha => ?_, fun b _ => rfl, ?_, ?_, ?_⟩
      · rcases a with _ | a
        · simpa using hu
        · rw [show m + 1 - 1 - (a + 1) = m - 1 - a by omega]
          exact hU a (by omega)
      · simp only [gridNames, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        congr 1
        simp only [rowNames]
        exact List.flatMap_congr fun b hb => by simp [hV b (List.mem_range.1 hb)]
      · rw [gridCode, gridCode, Finset.sum_range_succ', add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [show m + 1 - 1 - (a + 1) = m - 1 - a by omega]
        · rw [Nat.add_sub_cancel, Nat.sub_zero]
          exact Finset.sum_congr rfl fun b hb => by simp [hV b (Finset.mem_range.1 hb)]
      · rw [band_succ, List.append_assoc, List.singleton_append]
        congr 1
        rw [show m + 1 - 1 - m = 0 by omega]
        congr 1
        refine band_congr fun p hp => ?_
        rw [show m + 1 - 1 - p = (m - 1 - p) + 1 by omega]
    · rintro ⟨U, V, hU, hV, rfl, rfl, rfl⟩
      refine ⟨_, _, band m x ++ (band n (fun b => V b 1) ++ U 0 n :: B), _, _,
        (reads_shift m (length_band m x)).2 ⟨_, rfl, (reads_row n).2 ⟨U 0, fun b => V b 1,
          by simpa using hU 0 m.succ_pos, rfl, rfl, rfl⟩⟩,
        ih.2 ⟨fun a => U (a + 1), fun b a => V b (a + 1), fun a ha => ?_, fun b _ => rfl, rfl,
          rfl, ?_⟩, ?_, ?_⟩
      · show U (a + 1) 0 = _
        rw [hU (a + 1) (by omega), show m + 1 - 1 - (a + 1) = m - 1 - a by omega]
      · rw [band_succ, List.append_assoc, List.singleton_append]
        congr 1
        rw [show m + 1 - 1 - m = 0 by omega]
        congr 1
        refine band_congr fun p hp => ?_
        rw [show m + 1 - 1 - p = (m - 1 - p) + 1 by omega]
      · simp [gridNames, List.range_succ_eq_map, List.flatMap_map]
      · rw [gridCode, gridCode, Finset.sum_range_succ', add_comm]
        congr 1
        · rw [Nat.add_sub_cancel, Nat.sub_zero]
          exact rowCode_congr_left hV
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [show m + 1 - 1 - (a + 1) = m - 1 - a by omega]

/-- **The crossing of two bands.** -/
theorem reads_grid {p n : ℕ} {o : Bool} {A : List β} (hA : A.length = p) {x y : ℕ → β}
    {B N : List β} {C : Multiset (Quad β)} {M : List β} :
    Reads o (grid p n) (A ++ (band n x ++ (band n y ++ B))) N C M ↔ ∃ U V : ℕ → ℕ → β,
      (∀ a < n, U a 0 = x (n - 1 - a)) ∧ (∀ b < n, V b 0 = y b) ∧ N = gridNames n n U V ∧
        C = gridCode (o ^^ p.bodd) n n U V ∧
        M = A ++ (band n (fun b => V b n) ++ (band n (fun q => U (n - 1 - q) n) ++ B)) := by
  rw [grid_eq_map, reads_shift p hA]
  constructor
  · rintro ⟨M', rfl, h⟩
    obtain ⟨U, V, hU, hV, h1, h2, rfl⟩ := (reads_rows n n).1 h
    exact ⟨U, V, hU, hV, h1, h2, rfl⟩
  · rintro ⟨U, V, hU, hV, h1, h2, rfl⟩
    exact ⟨_, rfl, (reads_rows n n).2 ⟨U, V, hU, hV, h1, h2, rfl⟩⟩

theorem peaks_zero_succ (n : ℕ) :
    peaks 0 (n + 1) = .peak 0 :: (peaks 0 n).map (Piece.shift 1) := by
  simp [peaks, Piece.shift, List.range_succ_eq_map, Function.comp_def, Nat.add_comm 1]

/-- Nested maxima at the left end. -/
theorem reads_peaks_zero [Nonempty β] : ∀ (n : ℕ) {o : Bool} {l N : List β}
    {C : Multiset (Quad β)} {M : List β},
    Reads o (peaks 0 n) l N C M ↔ ∃ X : ℕ → β, N = band n X ∧ C = 0 ∧
      M = band n X ++ (band n (fun q => X (n - 1 - q)) ++ l) := by
  intro n
  induction n with
  | zero =>
    intro o l N C M
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨fun _ => Classical.arbitrary β, rfl, rfl, rfl⟩
    · rintro ⟨X, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    intro o l N C M
    rw [peaks_zero_succ]
    constructor
    · rintro ⟨N₁, C₁, j, N₂, C₂, hs, hr, rfl, rfl⟩
      obtain ⟨x, rfl, rfl, rfl⟩ := step_peak_zero.1 hs
      obtain ⟨m', rfl, hm⟩ := (reads_shift 1 (A := [x]) (l := x :: l) rfl).1 hr
      obtain ⟨X, rfl, rfl, rfl⟩ := ih.1 hm
      refine ⟨fun | 0 => x | j + 1 => X j, ?_, add_zero _, ?_⟩
      · simp [band_succ']
      · rw [band_succ', band_succ n (fun q => _)]
        simp only [List.cons_append, List.nil_append, List.append_assoc, Nat.add_sub_cancel,
          Nat.sub_self, List.cons.injEq, true_and]
        congr 2
        refine band_congr fun q hq => ?_
        rw [show n - q = (n - 1 - q) + 1 by omega]
    · rintro ⟨X, rfl, rfl, rfl⟩
      refine ⟨[X 0], 0, X 0 :: X 0 :: l, band n (fun j => X (j + 1)), 0,
        step_peak_zero.2 ⟨_, rfl, rfl, rfl⟩, ?_, by simp [band_succ'], (add_zero 0).symm⟩
      refine (reads_shift 1 (A := [X 0]) (l := X 0 :: l) rfl).2
        ⟨_, ?_, ih.2 ⟨fun j => X (j + 1), rfl, rfl, rfl⟩⟩
      rw [band_succ', band_succ n (fun q => _)]
      simp only [List.cons_append, List.nil_append, List.append_assoc, Nat.add_sub_cancel,
        Nat.sub_self, List.cons.injEq, true_and]
      congr 2
      refine band_congr fun q hq => ?_
      rw [show n - q = (n - 1 - q) + 1 by omega]

/-- **Nested maxima.** -/
theorem reads_peaks [Nonempty β] {p n : ℕ} {o : Bool} {A : List β} (hA : A.length = p)
    {l N : List β} {C : Multiset (Quad β)} {M : List β} :
    Reads o (peaks p n) (A ++ l) N C M ↔ ∃ X : ℕ → β, N = band n X ∧ C = 0 ∧
      M = A ++ (band n X ++ (band n (fun q => X (n - 1 - q)) ++ l)) := by
  rw [show peaks p n = (peaks 0 n).map (Piece.shift p) by simp [peaks, Piece.shift],
    reads_shift p hA]
  constructor
  · rintro ⟨M', rfl, h⟩
    obtain ⟨X, h1, h2, rfl⟩ := (reads_peaks_zero n).1 h
    exact ⟨X, h1, h2, rfl⟩
  · rintro ⟨X, h1, h2, rfl⟩
    exact ⟨_, rfl, (reads_peaks_zero n).2 ⟨X, h1, h2, rfl⟩⟩

theorem valleys_zero_succ (n : ℕ) :
    valleys 0 (n + 1) = (valleys 0 n).map (Piece.shift 1) ++ [.valley 0] := by
  simp only [valleys, List.range_succ, List.map_append, List.map_map, List.map_cons,
    List.map_nil]
  congr 1
  · refine List.map_congr_left fun a ha => ?_
    have := List.mem_range.1 ha
    simp only [Function.comp_apply, Piece.shift, Piece.valley.injEq]
    omega
  · simp

/-- Nested minima at the left end. -/
theorem reads_valleys_zero : ∀ (n : ℕ) {o : Bool} {X Y : ℕ → β} {B N : List β}
    {C : Multiset (Quad β)} {M : List β},
    Reads o (valleys 0 n) (band n X ++ (band n Y ++ B)) N C M ↔
      N = [] ∧ C = 0 ∧ (∀ q < n, Y q = X (n - 1 - q)) ∧ M = B := by
  intro n
  induction n with
  | zero =>
    intro o X Y B N C M
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, fun q hq => absurd hq (Nat.not_lt_zero q), rfl⟩
    · rintro ⟨rfl, rfl, -, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    intro o X Y B N C M
    rw [valleys_zero_succ, band_succ' n X, band_succ n Y, List.append_assoc, List.singleton_append,
      reads_append]
    constructor
    · rintro ⟨N₁, C₁, j, N₂, C₂, h1, h2, rfl, rfl⟩
      obtain ⟨j', rfl, hj⟩ := (reads_shift 1 (A := [X 0]) rfl).1 h1
      obtain ⟨rfl, rfl, hY, rfl⟩ := ih.1 hj
      obtain ⟨x, rfl, rfl, e⟩ := step_valley_zero.1 (reads_singleton.1 h2)
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      refine ⟨rfl, add_zero _, fun q hq => ?_, e.2.2.symm⟩
      rcases Nat.lt_or_ge q n with h | h
      · rw [hY q h]
        congr 1
        omega
      · rw [show q = n by omega, show n + 1 - 1 - n = 0 by omega, e.1, e.2.1]
    · rintro ⟨rfl, rfl, hY, rfl⟩
      refine ⟨[], 0, X 0 :: Y n :: M, [], 0, (reads_shift 1 (A := [X 0]) rfl).2
        ⟨_, rfl, ih.2 ⟨rfl, rfl, fun q hq => ?_, rfl⟩⟩, reads_singleton.2
        (step_valley_zero.2 ⟨X 0, rfl, rfl, ?_⟩), rfl, (add_zero 0).symm⟩
      · rw [hY q (by omega)]
        congr 1
        omega
      · rw [hY n (by omega), show n + 1 - 1 - n = 0 by omega]

/-- **Nested minima.** -/
theorem reads_valleys {p n : ℕ} {o : Bool} {A : List β} (hA : A.length = p) {X Y : ℕ → β}
    {B N : List β} {C : Multiset (Quad β)} {M : List β} :
    Reads o (valleys p n) (A ++ (band n X ++ (band n Y ++ B))) N C M ↔
      N = [] ∧ C = 0 ∧ (∀ q < n, Y q = X (n - 1 - q)) ∧ M = A ++ B := by
  rw [show valleys p n = (valleys 0 n).map (Piece.shift p) by simp [valleys, Piece.shift],
    reads_shift p hA]
  constructor
  · rintro ⟨M', rfl, h⟩
    obtain ⟨h1, h2, h3, rfl⟩ := (reads_valleys_zero n).1 h
    exact ⟨h1, h2, h3, rfl⟩
  · rintro ⟨h1, h2, h3, rfl⟩
    exact ⟨_, rfl, (reads_valleys_zero n).2 ⟨h1, h2, h3, rfl⟩⟩

theorem map_gridNames (f : β → γ) (m n : ℕ) (U V : ℕ → ℕ → β) :
    (gridNames m n U V).map f =
      gridNames m n (fun a b => f (U a b)) (fun b a => f (V b a)) := by
  simp [gridNames, rowNames, List.map_flatMap]

theorem gridNames_congr {m n : ℕ} {U U' V V' : ℕ → ℕ → β}
    (hU : ∀ a < m, ∀ b ≤ n, U a b = U' a b) (hV : ∀ b < n, ∀ a ≤ m, V b a = V' b a) :
    gridNames m n U V = gridNames m n U' V' := by
  refine List.flatMap_congr fun a ha => List.flatMap_congr fun b hb => ?_
  have ha := List.mem_range.1 ha
  have hb := List.mem_range.1 hb
  show [V b (a + 1), U a (b + 1)] = [V' b (a + 1), U' a (b + 1)]
  rw [hU a ha (b + 1) hb, hV b hb (a + 1) ha]

theorem mem_gridNames_left {m n a b : ℕ} {U V : ℕ → ℕ → β} (ha : a < m) (hb : b < n) :
    U a (b + 1) ∈ gridNames m n U V :=
  List.mem_flatMap.2 ⟨a, List.mem_range.2 ha,
    List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, by simp⟩⟩

theorem mem_gridNames_right {m n a b : ℕ} {U V : ℕ → ℕ → β} (ha : a < m) (hb : b < n) :
    V b (a + 1) ∈ gridNames m n U V :=
  List.mem_flatMap.2 ⟨a, List.mem_range.2 ha,
    List.mem_flatMap.2 ⟨b, List.mem_range.2 hb, by simp⟩⟩

end PlatWord

end KhovanovB
