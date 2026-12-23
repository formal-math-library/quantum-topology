/-
The readings of the word of the cable of the kinked mirror diagram.
-/
import Canon.Lemmas.Khovanov.CableBound.GridDrawing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Readings of the word of the cable

The word `cableWord n` has eleven grids.  They are numbered as the crossings of the kinked mirror
code: from the top the curls are `10, 9, 8, 7, 6, 5`, below them stand `3`, `4`, `0`, `1`, `2`.
The sides of a grid are numbered `0, 1, 2, 3` from the one at the top left, counterclockwise, and
on a side `(k, j)` the lanes are counted from the corner that it shares with the side to which
the smoothing `0` joins it.  A reading of the word is the same as names along the strands of the
eleven grids that agree along the twenty-two bands between the sides.

## Main definitions and results

* `KhovanovB.PlatWord.links`: the bands.
* `KhovanovB.PlatWord.reads_cableWord`, `KhovanovB.PlatWord.exists_glue_of_reads`: the readings.
-/

namespace KhovanovB

namespace PlatWord

variable {β γ : Type*}

/-- Whether the grid with this number starts in an odd band. -/
def oddBand (k : ℕ) : Bool := decide (5 ≤ k)

/-- The bands between the sides of the grids. -/
def links : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((10, 3), (0, 3)), ((3, 3), (4, 0)), ((4, 3), (0, 0)),
    ((10, 0), (10, 1)), ((9, 0), (9, 1)), ((8, 0), (8, 1)), ((7, 0), (7, 1)), ((6, 0), (6, 1)),
    ((5, 0), (5, 1)),
    ((10, 2), (9, 3)), ((9, 2), (8, 3)), ((8, 2), (7, 3)), ((7, 2), (6, 3)), ((6, 2), (5, 3)),
    ((5, 2), (3, 0)),
    ((0, 1), (1, 0)), ((0, 2), (1, 3)), ((1, 1), (2, 0)), ((1, 2), (2, 3)),
    ((4, 2), (2, 1)), ((3, 2), (4, 1)), ((3, 1), (2, 2))]

/-- The new names of a grid with a curl. -/
def kinkNames (n : ℕ) (U V : ℕ → ℕ → β) : List β := band n (fun a => U a 0) ++ gridNames n n U V

/-- The new names of a reading of the word, in order. -/
def cableNames (n : ℕ) (U V : ℕ → ℕ → ℕ → β) : List β :=
  band n (fun b => V 10 b 0) ++ (band n (fun b => V 3 b 0) ++ band n (fun b => V 4 b 0)) ++
    [10, 9, 8, 7, 6, 5].flatMap (fun k => kinkNames n (U k) (V k)) ++
    [3, 4, 0, 1, 2].flatMap fun k => gridNames n n (U k) (V k)

/-- A band across a curl. -/
theorem reads_kinkCable [Nonempty β] {n : ℕ} {x : ℕ → β} {B N : List β}
    {C : Multiset (Quad β)} {M : List β} :
    Reads false (kinkCable n) (band n x ++ B) N C M ↔ ∃ U V : ℕ → ℕ → β,
      (∀ b < n, V b 0 = x b) ∧ (∀ q < n, V q n = U (n - 1 - q) 0) ∧ N = kinkNames n U V ∧
        C = gridCode n.bodd n n U V ∧ M = band n (fun q => U (n - 1 - q) n) ++ B := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, _, h12, h3, rfl, rfl⟩ := reads_append.1 h
    obtain ⟨_, _, _, _, _, h1, h2, rfl, rfl⟩ := reads_append.1 h12
    obtain ⟨Z, rfl, rfl, rfl⟩ := (reads_peaks (p := 0) (A := []) rfl).1 h1
    obtain ⟨U, V, hU, hV, rfl, rfl, rfl⟩ := (reads_grid (length_band n Z)).1 h2
    obtain ⟨rfl, rfl, hY, rfl⟩ := (reads_valleys (p := 0) (A := []) rfl).1 h3
    have hZ : ∀ a < n, U a 0 = Z a := fun a ha => by
      rw [hU a ha, show n - 1 - (n - 1 - a) = a by omega]
    refine ⟨U, V, hV, fun q hq => ?_, ?_, by simp, rfl⟩
    · rw [hY q hq, hZ _ (by omega)]
    · rw [List.append_nil, kinkNames, band_congr hZ]
  · rintro ⟨U, V, hV, hl, rfl, rfl, rfl⟩
    refine reads_append.2 ⟨kinkNames n U V, gridCode n.bodd n n U V,
      band n (fun a => U a 0) ++ (band n (fun b => V b n) ++
        (band n (fun q => U (n - 1 - q) n) ++ B)), [], 0, reads_append.2
      ⟨_, _, _, _, _, (reads_peaks (p := 0) (A := []) rfl).2 ⟨fun a => U a 0, rfl, rfl, rfl⟩,
        (reads_grid (length_band n _)).2 ⟨U, V, fun a ha => ?_, hV, rfl, rfl, rfl⟩, rfl, ?_⟩,
      (reads_valleys (p := 0) (A := []) rfl).2 ⟨rfl, rfl, hl, rfl⟩, (List.append_nil _).symm,
      (add_zero _).symm⟩
    · show U a 0 = U (n - 1 - (n - 1 - a)) 0
      rw [show n - 1 - (n - 1 - a) = a by omega]
    · simp

theorem times_six (w : List Piece) :
    times 6 w = w ++ (w ++ (w ++ (w ++ (w ++ w)))) := by
  simp [times, List.replicate_succ]

theorem times_three (w : List Piece) : times 3 w = w ++ (w ++ w) := by
  simp [times, List.replicate_succ]

/-- **Every labelling that agrees along the bands is a reading.** -/
theorem reads_cableWord [Nonempty β] {n : ℕ} {U V : ℕ → ℕ → ℕ → β} (h : Glue oddBand links n U V) :
    Reads false (cableWord n) [] (cableNames n U V) (gridsCode oddBand 11 n U V) [] := by
  simp only [Glue, links, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at h
  obtain ⟨e1, e2, e3, l10, l9, l8, l7, l6, l5, c10, c9, c8, c7, c6, c5, g1, g2, g3, g4, v1, v2,
    v3⟩ := h
  simp only [bandAt, lab, oddBand, Nat.reduceLeDiff, decide_true, decide_false, if_true,
    if_false, Bool.false_eq_true, Nat.sub_zero] at *
  have hr : ∀ q < n, n - 1 - (n - 1 - q) = q := fun q hq => by omega
  let X : ℕ → ℕ → β := fun k b => V k b 0
  let R : ℕ → ℕ → β := fun k q => V k (n - 1 - q) 0
  let bl : ℕ → ℕ → β := fun k b => V k b n
  let br : ℕ → ℕ → β := fun k q => U k (n - 1 - q) n
  let rest : List β :=
    band n (X 3) ++ (band n (R 3) ++ (band n (X 4) ++ (band n (R 4) ++ band n (R 10))))
  have ht : Reads false (top n) [] (band n (X 10) ++ (band n (X 3) ++ band n (X 4))) 0
      (band n (X 10) ++ rest) := by
    refine reads_append.2 ⟨band n (X 10) ++ band n (X 3), 0,
      band n (X 10) ++ (band n (X 3) ++ (band n (R 3) ++ band n (R 10))), band n (X 4), 0,
      reads_append.2 ⟨_, _, band n (X 10) ++ band n (R 10), _, _,
        (reads_peaks (p := 0) (A := []) rfl).2 ⟨X 10, rfl, rfl, (by simp [R, X])⟩,
        (reads_peaks (length_band n (X 10))).2 ⟨X 3, rfl, rfl, rfl⟩, rfl, (add_zero 0).symm⟩,
      ?_, by simp, (add_zero 0).symm⟩
    have h3 : Reads false (peaks (3 * n) n)
        ((band n (X 10) ++ (band n (X 3) ++ band n (R 3))) ++ band n (R 10)) (band n (X 4)) 0
        ((band n (X 10) ++ (band n (X 3) ++ band n (R 3))) ++
          (band n (X 4) ++ (band n (R 4) ++ band n (R 10)))) :=
      (reads_peaks (by simp; omega)).2 ⟨X 4, rfl, rfl, rfl⟩
    simpa [rest] using h3
  have hk : Reads false (times 6 (kinkCable n)) (band n (X 10) ++ rest)
      ([10, 9, 8, 7, 6, 5].flatMap fun k => kinkNames n (U k) (V k))
      (gridCode n.bodd n n (U 10) (V 10) + (gridCode n.bodd n n (U 9) (V 9) +
        (gridCode n.bodd n n (U 8) (V 8) + (gridCode n.bodd n n (U 7) (V 7) +
          (gridCode n.bodd n n (U 6) (V 6) + gridCode n.bodd n n (U 5) (V 5))))))
      (band n (br 5) ++ rest) := by
    have key : ∀ k, ∀ x : ℕ → β, (∀ b < n, V k b 0 = x b) →
        (∀ p < n, U k (n - 1 - (n - 1 - p)) 0 = V k (n - 1 - p) n) →
        Reads false (kinkCable n) (band n x ++ rest) (kinkNames n (U k) (V k))
          (gridCode n.bodd n n (U k) (V k)) (band n (br k) ++ rest) := fun k x hx hl =>
      reads_kinkCable.2 ⟨U k, V k, hx, fun q hq => by
        have := hl (n - 1 - q) (by omega)
        rw [hr q hq] at this
        exact this.symm, rfl, rfl, rfl⟩
    have step : ∀ k k', (∀ p < n, U k (n - 1 - p) n = V k' (n - 1 - (n - 1 - p)) 0) →
        ∀ b < n, V k' b 0 = br k b := fun k k' hc b hb => by
      have := hc b hb
      rw [hr b hb] at this
      exact this.symm
    rw [times_six]
    exact reads_append.2 ⟨_, _, _, _, _, key 10 _ (fun b _ => rfl) l10, reads_append.2
      ⟨_, _, _, _, _, key 9 _ (step 10 9 c10) l9, reads_append.2
        ⟨_, _, _, _, _, key 8 _ (step 9 8 c9) l8, reads_append.2
          ⟨_, _, _, _, _, key 7 _ (step 8 7 c8) l7, reads_append.2
            ⟨_, _, _, _, _, key 6 _ (step 7 6 c7) l6, key 5 _ (step 6 5 c6) l5, rfl, rfl⟩,
            rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, by simp, rfl⟩
  have hb : Reads false (bottom n) (band n (br 5) ++ rest)
      ([3, 4, 0, 1, 2].flatMap fun k => gridNames n n (U k) (V k))
      (gridCode false n n (U 3) (V 3) + gridCode false n n (U 4) (V 4) +
        (gridCode false n n (U 0) (V 0) + (gridCode false n n (U 1) (V 1) +
          gridCode false n n (U 2) (V 2)))) [] := by
    have b2 : (2 * n).bodd = false := by simp [Nat.bodd_mul]
    have b4 : (4 * n).bodd = false := by simp [Nat.bodd_mul]
    have k3 : Reads false (grid 0 n) (band n (br 5) ++ rest) (gridNames n n (U 3) (V 3))
        (gridCode false n n (U 3) (V 3)) (band n (bl 3) ++ (band n (br 3) ++
          (band n (R 3) ++ (band n (X 4) ++ (band n (R 4) ++ band n (R 10)))))) :=
      (reads_grid (p := 0) (A := []) rfl).2 ⟨U 3, V 3, fun a ha => by
        have := c5 (n - 1 - a) (by omega)
        rw [hr a ha] at this
        show U 3 a 0 = U 5 (n - 1 - (n - 1 - a)) n
        rw [hr a ha]
        exact this.symm, fun b _ => rfl, rfl, rfl, rfl⟩
    have k4 : Reads false (grid (2 * n) n) ((band n (bl 3) ++ band n (br 3)) ++
        (band n (R 3) ++ (band n (X 4) ++ (band n (R 4) ++ band n (R 10)))))
        (gridNames n n (U 4) (V 4)) (gridCode false n n (U 4) (V 4))
        ((band n (bl 3) ++ band n (br 3)) ++
          (band n (bl 4) ++ (band n (br 4) ++ (band n (R 4) ++ band n (R 10))))) :=
      (reads_grid (by simp; omega)).2 ⟨U 4, V 4, fun a ha => by
        have := e2 (n - 1 - a) (by omega)
        rw [hr a ha] at this
        show U 4 a 0 = V 3 (n - 1 - (n - 1 - a)) 0
        rw [hr a ha]
        exact this.symm, fun b _ => rfl, rfl, by simp [b2], rfl⟩
    let A : List β := band n (bl 3) ++ (band n (br 3) ++ (band n (bl 4) ++ band n (br 4)))
    have hA : A.length = 4 * n := by simp [A]; omega
    have k0 : Reads false (grid (4 * n) n) (A ++ (band n (R 4) ++ (band n (R 10) ++ [])))
        (gridNames n n (U 0) (V 0)) (gridCode false n n (U 0) (V 0))
        (A ++ (band n (bl 0) ++ (band n (br 0) ++ []))) :=
      (reads_grid hA).2 ⟨U 0, V 0, fun a ha => by
        have := e3 (n - 1 - a) (by omega)
        rw [hr a ha] at this
        show U 0 a 0 = V 4 (n - 1 - (n - 1 - a)) 0
        rw [hr a ha]
        exact this.symm, fun b hb => by
        have := e1 (n - 1 - b) (by omega)
        rw [hr b hb] at this
        exact this.symm, rfl, by simp [b4], rfl⟩
    have kk : ∀ k k', (∀ p < n, V k p n = U k' (n - 1 - p) 0) →
        (∀ p < n, U k p n = V k' (n - 1 - p) 0) →
        Reads false (grid (4 * n) n) (A ++ (band n (bl k) ++ (band n (br k) ++ [])))
          (gridNames n n (U k') (V k')) (gridCode false n n (U k') (V k'))
          (A ++ (band n (bl k') ++ (band n (br k') ++ []))) := fun k k' h1 h2 =>
      (reads_grid hA).2 ⟨U k', V k', fun a ha => by
        have := h1 (n - 1 - a) (by omega)
        rw [hr a ha] at this
        exact this.symm, fun b hb => by
        have := h2 (n - 1 - b) (by omega)
        rw [hr b hb] at this
        exact this.symm, rfl, by simp [b4], rfl⟩
    have w1 : Reads false (valleys (3 * n) n)
        ((band n (bl 3) ++ (band n (br 3) ++ band n (bl 4))) ++
          (band n (br 4) ++ (band n (bl 2) ++ band n (br 2)))) [] 0
        ((band n (bl 3) ++ (band n (br 3) ++ band n (bl 4))) ++ band n (br 2)) :=
      (reads_valleys (by simp; omega)).2 ⟨rfl, rfl, fun q hq => by
        have := v1 q hq
        show V 2 q n = U 4 (n - 1 - (n - 1 - q)) n
        rw [hr q hq]
        exact this.symm, rfl⟩
    have w2 : Reads false (valleys n n)
        (band n (bl 3) ++ (band n (br 3) ++ (band n (bl 4) ++ band n (br 2)))) [] 0
        (band n (bl 3) ++ band n (br 2)) :=
      (reads_valleys (length_band n _)).2 ⟨rfl, rfl, fun q hq => by
        have := v2 q hq
        show V 4 q n = U 3 (n - 1 - (n - 1 - q)) n
        rw [hr q hq]
        exact this.symm, rfl⟩
    have w3 : Reads false (valleys 0 n) (band n (bl 3) ++ (band n (br 2) ++ [])) [] 0 [] :=
      (reads_valleys (p := 0) (A := []) rfl).2 ⟨rfl, rfl, fun q hq => by
        have := v3 (n - 1 - q) (by omega)
        exact this.symm, rfl⟩
    simp only [List.append_assoc, List.append_nil, A] at k4 k0 kk w1 w3
    refine reads_append.2 ⟨_, _, _, _, _, reads_append.2 ⟨_, _, _, _, _,
      reads_append.2 ⟨_, _, _, _, _, k3, k4, rfl, rfl⟩,
      ((times_three _).symm ▸ reads_append.2 ⟨_, _, _, _, _, k0, reads_append.2
        ⟨_, _, _, _, _, kk 0 1 g1 g2, kk 1 2 g3 g4, rfl, rfl⟩, rfl, rfl⟩), rfl, rfl⟩,
      reads_append.2 ⟨_, _, _, _, _, reads_append.2 ⟨_, _, _, _, _, w1, w2, rfl, rfl⟩, w3,
        rfl, rfl⟩, by simp, by simp⟩
  refine reads_append.2 ⟨_, _, _, _, _, reads_append.2 ⟨_, _, _, _, _, ht, hk, rfl, rfl⟩, hb,
    rfl, ?_⟩
  simp only [gridsCode, Finset.sum_range_succ, Finset.sum_range_zero, oddBand, Nat.reduceLeDiff,
    decide_true, decide_false, Bool.true_and, Bool.false_and]
  abel

/-- **Every reading is a labelling that agrees along the bands.** -/
theorem exists_glue_of_reads [Nonempty β] {n : ℕ} {N : List β} {C : Multiset (Quad β)}
    (h : Reads false (cableWord n) [] N C []) :
    ∃ U V, Glue oddBand links n U V ∧ N = cableNames n U V := by
  obtain ⟨_, _, _, _, _, h₁, hb, rfl, -⟩ := reads_append.1 h
  obtain ⟨_, _, _, _, _, ht, hk, rfl, -⟩ := reads_append.1 h₁
  obtain ⟨_, _, _, _, _, ht₂, hp₃, rfl, -⟩ := reads_append.1 ht
  obtain ⟨_, _, _, _, _, hp₁, hp₂, rfl, -⟩ := reads_append.1 ht₂
  obtain ⟨X, rfl, -, rfl⟩ := (reads_peaks (p := 0) (A := []) rfl).1 hp₁
  obtain ⟨Y, rfl, -, rfl⟩ := (reads_peaks (length_band n X)).1 hp₂
  obtain ⟨Z, rfl, -, rfl⟩ := (reads_peaks (p := 3 * n) (A :=
    band n X ++ (band n Y ++ band n fun q => Y (n - 1 - q)))
      (l := band n (fun q => X (n - 1 - q)) ++ []) (by simp; omega)).1
      (by simpa only [List.append_assoc] using hp₃)
  simp only [List.append_assoc, times_six] at hk
  obtain ⟨_, _, _, _, _, k₁, hk, rfl, -⟩ := reads_append.1 hk
  obtain ⟨U10, V10, x10, l10, rfl, -, rfl⟩ := reads_kinkCable.1 k₁
  obtain ⟨_, _, _, _, _, k₂, hk, rfl, -⟩ := reads_append.1 hk
  obtain ⟨U9, V9, x9, l9, rfl, -, rfl⟩ := reads_kinkCable.1 k₂
  obtain ⟨_, _, _, _, _, k₃, hk, rfl, -⟩ := reads_append.1 hk
  obtain ⟨U8, V8, x8, l8, rfl, -, rfl⟩ := reads_kinkCable.1 k₃
  obtain ⟨_, _, _, _, _, k₄, hk, rfl, -⟩ := reads_append.1 hk
  obtain ⟨U7, V7, x7, l7, rfl, -, rfl⟩ := reads_kinkCable.1 k₄
  obtain ⟨_, _, _, _, _, k₅, k₆, rfl, -⟩ := reads_append.1 hk
  obtain ⟨U6, V6, x6, l6, rfl, -, rfl⟩ := reads_kinkCable.1 k₅
  obtain ⟨U5, V5, x5, l5, rfl, -, rfl⟩ := reads_kinkCable.1 k₆
  obtain ⟨_, _, _, _, _, hg, hv, rfl, -⟩ := reads_append.1 hb
  obtain ⟨_, _, _, _, _, hg₂, hg, rfl, -⟩ := reads_append.1 hg
  obtain ⟨_, _, _, _, _, hg₃, hg₄, rfl, -⟩ := reads_append.1 hg₂
  obtain ⟨U3, V3, x3, y3, rfl, -, rfl⟩ := (reads_grid (p := 0) (A := []) rfl).1 hg₃
  obtain ⟨U4, V4, x4, y4, rfl, -, rfl⟩ := (reads_grid (p := 2 * n)
    (A := band n (fun b => V3 b n) ++ band n (fun q => U3 (n - 1 - q) n)) (by simp; omega)).1
      (by simpa only [List.append_assoc, List.nil_append] using hg₄)
  rw [times_three] at hg
  obtain ⟨_, _, _, _, _, hg₀, hg, rfl, -⟩ := reads_append.1 hg
  have hA : (band n (fun b => V3 b n) ++ (band n (fun q => U3 (n - 1 - q) n) ++
      (band n (fun b => V4 b n) ++ band n (fun q => U4 (n - 1 - q) n)))).length = 4 * n := by
    simp; omega
  obtain ⟨U0, V0, x0, y0, rfl, -, rfl⟩ := (reads_grid (B := []) hA).1
    (by simpa only [List.append_assoc, List.nil_append, List.append_nil] using hg₀)
  obtain ⟨_, _, _, _, _, hg₁, hg₂, rfl, -⟩ := reads_append.1 hg
  obtain ⟨U1, V1, x1, y1, rfl, -, rfl⟩ := (reads_grid hA).1 hg₁
  obtain ⟨U2, V2, x2, y2, rfl, -, rfl⟩ := (reads_grid hA).1 hg₂
  obtain ⟨_, _, _, _, _, hv', hw₃, rfl, -⟩ := reads_append.1 hv
  obtain ⟨_, _, _, _, _, hw₁, hw₂, rfl, -⟩ := reads_append.1 hv'
  obtain ⟨rfl, -, v1, rfl⟩ := (reads_valleys (p := 3 * n) (A := band n (fun b => V3 b n) ++
    (band n (fun q => U3 (n - 1 - q) n) ++ band n (fun b => V4 b n))) (by simp; omega)).1
      (by simpa only [List.append_assoc] using hw₁)
  obtain ⟨rfl, -, v2, rfl⟩ := (reads_valleys (length_band n _)).1
    (by simpa only [List.append_assoc] using hw₂)
  obtain ⟨rfl, -, v3, -⟩ := (reads_valleys (p := 0) (A := []) rfl).1 hw₃
  let W : List (ℕ → ℕ → β) := [U0, U1, U2, U3, U4, U5, U6, U7, U8, U9, U10]
  let W' : List (ℕ → ℕ → β) := [V0, V1, V2, V3, V4, V5, V6, V7, V8, V9, V10]
  have hr : ∀ q < n, n - 1 - (n - 1 - q) = q := fun q hq => by omega
  refine ⟨fun k => W.getD k U0, fun k => W'.getD k V0, fun q hq p hp => ?_, ?_⟩
  · have hp' : n - 1 - p < n := by omega
    have v3' : U2 p n = V3 p n := by simpa [hr p hp] using v3 (n - 1 - p) hp'
    simp only [links, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [bandAt, lab, oddBand, W, W', hr p hp, x10, x9, x8, x7, x6, x5, x3, x4, x0, x1, x2,
        y3, y4, y0, y1, y2, l10, l9, l8, l7, l6, l5, v1, v2, v3', hp, hp']
  · have e10 : band n (fun b => V10 b 0) = band n X := band_congr x10
    have e3 : band n (fun b => V3 b 0) = band n Y := band_congr y3
    have e4 : band n (fun b => V4 b 0) = band n Z := band_congr y4
    simp [cableNames, W, W', e10, e3, e4]

theorem map_cableNames (f : β → γ) (n : ℕ) (U V : ℕ → ℕ → ℕ → β) :
    (cableNames n U V).map f =
      cableNames n (fun k a b => f (U k a b)) fun k b a => f (V k b a) := by
  simp [cableNames, kinkNames, map_band, map_gridNames]

theorem cableNames_congr {n : ℕ} {U U' V V' : ℕ → ℕ → ℕ → β}
    (hU : ∀ k < 11, ∀ a < n, ∀ b ≤ n, U k a b = U' k a b)
    (hV : ∀ k < 11, ∀ b < n, ∀ a ≤ n, V k b a = V' k b a) :
    cableNames n U V = cableNames n U' V' := by
  have hb : ∀ k < 11, band n (fun b => V k b 0) = band n fun b => V' k b 0 := fun k hk =>
    band_congr fun b hb => hV k hk b hb 0 n.zero_le
  have hg : ∀ k < 11, gridNames n n (U k) (V k) = gridNames n n (U' k) (V' k) := fun k hk =>
    gridNames_congr (hU k hk) (hV k hk)
  rw [cableNames, cableNames, hb 10 (by omega), hb 3 (by omega), hb 4 (by omega)]
  congr 1
  · congr 1
    refine List.flatMap_congr fun k hk => ?_
    have hk' : k < 11 := by simp at hk; omega
    rw [kinkNames, kinkNames, hg k hk', band_congr fun a ha => hU k hk' a ha 0 n.zero_le]
  · refine List.flatMap_congr fun k hk => hg k ?_
    simp at hk; omega

theorem mem_cableNames_of_mem_gridNames {n k : ℕ} {U V : ℕ → ℕ → ℕ → β} {x : β} (hk : k < 11)
    (hx : x ∈ gridNames n n (U k) (V k)) : x ∈ cableNames n U V := by
  interval_cases k <;> simp [cableNames, kinkNames, hx]

/-- Every name of a labelling that agrees along the bands is among the new names. -/
theorem lab_mem_cableNames {n : ℕ} {U V : ℕ → ℕ → ℕ → β} (h : Glue oddBand links n U V)
    {k j r s : ℕ}
    (hk : k < 11) (hj : j < 4) (hr : r < n) (hs : s < n) :
    lab n U V (k, j) r s ∈ cableNames n U V := by
  have hr' : n - 1 - r < n := by omega
  have inner : ∀ k' < 11, ∀ a < n, ∀ b < n, U k' a (b + 1) ∈ cableNames n U V ∧
      V k' b (a + 1) ∈ cableNames n U V := fun k' hk' a ha b hb =>
    ⟨mem_cableNames_of_mem_gridNames hk' (mem_gridNames_left ha hb),
      mem_cableNames_of_mem_gridNames hk' (mem_gridNames_right ha hb)⟩
  have low : ∀ k' < 11, ∀ r' < n, lab n U V (k', 1) r' 0 ∈ cableNames n U V ∧
      lab n U V (k', 2) r' 0 ∈ cableNames n U V := fun k' hk' r' hr' => by
    have h1 := (inner k' hk' (n - 1) (by omega) r' hr').2
    have h2 := (inner k' hk' r' hr' (n - 1) (by omega)).1
    rw [show n - 1 + 1 = n by omega] at h1 h2
    exact ⟨h1, h2⟩
  obtain rfl | hs₀ := Nat.eq_zero_or_pos s
  · have key : ∀ q ∈ links, ∀ p < n, bandAt oddBand n U V q.1 p ∈ cableNames n U V := by
      intro q hq p hp
      have hp' : n - 1 - p < n := by omega
      have hV : ∀ k' ∈ [10, 3, 4], ∀ i < n, V k' i 0 ∈ cableNames n U V := fun k' hk' i hi => by
        have := mem_band (x := fun b => V k' b 0) hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
        rcases hk' with rfl | rfl | rfl <;> simp [cableNames, this]
      have hU : ∀ k' ∈ [10, 9, 8, 7, 6, 5], ∀ i < n, U k' i 0 ∈ cableNames n U V :=
        fun k' hk' i hi => by
        refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨k', hk', ?_⟩))
        exact List.mem_append_left _ (mem_band (x := fun a => U k' a 0) hi)
      simp only [links, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
          | exact (low _ (by omega) _ (by split <;> omega)).1
          | exact (low _ (by omega) _ (by split <;> omega)).2
          | exact hV _ (by decide) _ (by split <;> omega)
          | exact hU _ (by decide) _ (by split <;> omega)
    have hmem : ∀ a < 11, ∀ i < 4, ∃ q ∈ links, q.1 = (a, i) ∨ q.2 = (a, i) := by decide
    obtain ⟨q, hq, hq'⟩ := hmem k hk j hj
    set p := if oddBand k then n - 1 - r else r with hp
    have hpn : p < n := by rw [hp]; split <;> omega
    have hlab : bandAt oddBand n U V (k, j) p = lab n U V (k, j) r 0 := by
      rw [bandAt, hp]
      cases oddBand k <;> simp [show n - 1 - (n - 1 - r) = r by omega]
    rcases hq' with e | e
    · rw [← hlab, ← e]; exact key q hq p hpn
    · rw [← hlab, ← e, ← h q hq p hpn]; exact key q hq p hpn
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have h1 := inner k hk (n - 1 - r) hr' t (by omega)
    have h2 := inner k hk t (by omega) (n - 1 - r) hr'
    have h3 := inner k hk r hr (n - 1 - (t + 1)) (by omega)
    have h4 := inner k hk (n - 1 - (t + 1)) (by omega) r hr
    rw [show n - 1 - (t + 1) + 1 = n - (t + 1) by omega] at h3 h4
    interval_cases j
    exacts [h1.1, h4.2, h3.1, h2.2]

end PlatWord

end KhovanovB
