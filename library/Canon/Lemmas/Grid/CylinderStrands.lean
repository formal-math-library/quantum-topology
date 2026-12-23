/-
The rows met by a grid link drawn on a cylinder with windows.
-/
import Canon.Lemmas.Grid.BraidWord
import Canon.Lemmas.Grid.CylinderCurve

/-!
# The rows met by a grid link on a cylinder

A component of a grid link is drawn on a cylinder by an angle function `Θ` that increases
strictly and stays, along the `q`-th vertical segment of the component, within `w` of the angle
`κ (c + 1/2) + 2π W q` of its column `c` (`Grid.Diagram.windowAngle`); here `W q` counts the
turns made before the segment.  Between two consecutive windows the component runs along a row.
This file determines which rows are met at an angle outside all windows: at the angle `κ c`,
they are the rows of `Grid.Diagram.rowsBefore c`, each met once.

## Main definitions and results

* `Grid.Diagram.windowAngle`: the central angle of the window of a vertical segment.
* `Grid.Diagram.IsWindowed`: the hypotheses on the angle function of one component.
* `Grid.Diagram.IsWindowed.mem_horizontal`, `Grid.Diagram.IsWindowed.exists_horizontal`: between
  two windows the component is on a horizontal segment.
* `Grid.Diagram.mem_rowsBefore_of_windowAngle_le`: the row met near the angle `κ c` belongs to
  `rowsBefore c`, and the turn on which it is met is determined.
* `Grid.Diagram.eq_of_windowAngle_le`, `Grid.Diagram.exists_windowAngle_le_of_mem_rowsBefore`:
  every row of `rowsBefore c` is met exactly once.
-/

open Real

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The central angle of the window of the `q`-th vertical segment of the component of the
column `i`: the angle `κ (c + 1/2)` of its column `c`, plus `W q` full turns. -/
noncomputable def windowAngle (G : Diagram n) (κ : ℝ) (i : Fin n) (W : ℤ → ℤ) (q : ℤ) : ℝ :=
  κ * ((((G.next ^ q) i : ℕ) : ℝ) + 1 / 2) + 2 * π * W q

/-! ### Arithmetic of the windows -/

/-- Consecutive windows of a component are at least `κ` and at most `2π - κ` apart. -/
theorem windowAngle_add_one (G : Diagram n) {κ : ℝ} (hκ : 0 < κ) (hκn : κ * n ≤ 2 * π)
    (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    (q : ℤ) :
    G.windowAngle κ i W q + κ ≤ G.windowAngle κ i W (q + 1) ∧
      G.windowAngle κ i W (q + 1) ≤ G.windowAngle κ i W q + (2 * π - κ) := by
  have hne := zpow_add_one_ne G q i
  simp only [windowAngle, hW q]
  set a := (G.next ^ q) i with ha
  set b := (G.next ^ (q + 1)) i with hb
  have han : ((a : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast a.isLt
  have hbn : ((b : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast b.isLt
  have hxa : 0 ≤ κ * ((a : ℕ) : ℝ) := by positivity
  have hxb : 0 ≤ κ * ((b : ℕ) : ℝ) := by positivity
  have hxan := mul_le_mul_of_nonneg_left han hκ.le
  have hxbn := mul_le_mul_of_nonneg_left hbn hκ.le
  by_cases h : b < a
  · rw [if_pos h]
    have h1 : ((b : ℕ) : ℝ) + 1 ≤ (a : ℕ) := by exact_mod_cast h
    have h2 := mul_le_mul_of_nonneg_left h1 hκ.le
    push_cast
    constructor <;> linarith
  · rw [if_neg h]
    have h' : a < b := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne)
    have h1 : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast h'
    have h2 := mul_le_mul_of_nonneg_left h1 hκ.le
    push_cast
    constructor <;> linarith

/-- The turn on which a row is met near the angle `κ c`, in terms of the columns `a` of its `O`
and `b` of its `X`: a row met between the window of the column `a`, shifted by `T` turns back,
and the next window of its component, which is the window of the column `b` shifted by `T - Δ`
turns back, is met with `0 ≤ T ≤ Δ`; if `T = 0` then `a < c`, and if `T = Δ` then `c ≤ b`. -/
private theorem turn_bounds {κ w θ : ℝ} (hκ : 0 < κ) (hκn : κ * n ≤ 2 * π) (hw : 0 < w)
    {a b c : ℕ} (hb : b < n) (hc : c ≤ n) (hθ : |θ - κ * c| ≤ κ / 2 - w) {T Δ : ℤ}
    (h1 : κ * (a + 1 / 2) + w ≤ θ + 2 * π * T)
    (h2 : θ + 2 * π * T ≤ κ * (b + 1 / 2) + 2 * π * Δ - w) :
    0 ≤ T ∧ T ≤ Δ ∧ (T = 0 → a < c) ∧ (T = Δ → c ≤ b) := by
  obtain ⟨hθ1, hθ2⟩ := abs_le.1 hθ
  have hbn : (b : ℝ) + 1 ≤ n := by exact_mod_cast hb
  have hcn : (c : ℝ) ≤ n := by exact_mod_cast hc
  have hxa : 0 ≤ κ * (a : ℝ) := by positivity
  have hxc : 0 ≤ κ * (c : ℝ) := by positivity
  have hxbn := mul_le_mul_of_nonneg_left hbn hκ.le
  have hxcn := mul_le_mul_of_nonneg_left hcn hκ.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hT
    have hT' : T ≤ -1 := by omega
    have hTr : (T : ℝ) ≤ -1 := by exact_mod_cast hT'
    have := mul_le_mul_of_nonneg_left hTr (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  · by_contra hT
    have hT' : Δ + 1 ≤ T := by omega
    have hTr : (Δ : ℝ) + 1 ≤ T := by exact_mod_cast hT'
    have := mul_le_mul_of_nonneg_left hTr (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  · intro hT
    by_contra hac
    have hca : (c : ℝ) ≤ a := by exact_mod_cast not_lt.1 hac
    have := mul_le_mul_of_nonneg_left hca hκ.le
    rw [hT] at h1
    simp only [Int.cast_zero, mul_zero, add_zero] at h1
    linarith
  · intro hT
    by_contra hcb
    have hbc : (b : ℝ) + 1 ≤ c := by exact_mod_cast not_le.1 hcb
    have := mul_le_mul_of_nonneg_left hbc hκ.le
    rw [hT] at h2
    linarith

/-- Conversely to `turn_bounds`: near the angle `κ c` a row whose `O` is in the column `a` and
whose `X` is in the column `b` is met on the turn `T` between the windows of these columns, in
each of the three cases `a < c ≤ b` (`T = 0`), `a < c` with a turn in between (`T = 0`), and
`c ≤ b` with a turn in between (`T = 1`). -/
private theorem window_bounds_of_turn {κ w θ : ℝ} (hκ : 0 < κ) (hκn : κ * n ≤ 2 * π)
    {a b c : ℕ} (ha : a < n) (hc : c ≤ n) (hθ : |θ - κ * c| ≤ κ / 2 - w) {T Δ : ℤ}
    (h : (a < c ∧ c ≤ b ∧ T = 0 ∧ Δ = 0) ∨ (a < c ∧ T = 0 ∧ Δ = 1) ∨
      (c ≤ b ∧ T = 1 ∧ Δ = 1)) :
    κ * (a + 1 / 2) + w ≤ θ + 2 * π * T ∧
      θ + 2 * π * T ≤ κ * (b + 1 / 2) + 2 * π * Δ - w := by
  obtain ⟨hθ1, hθ2⟩ := abs_le.1 hθ
  have han : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
  have hcn : (c : ℝ) ≤ n := by exact_mod_cast hc
  have hxb : 0 ≤ κ * (b : ℝ) := by positivity
  have hxc : 0 ≤ κ * (c : ℝ) := by positivity
  have hxan := mul_le_mul_of_nonneg_left han hκ.le
  have hxcn := mul_le_mul_of_nonneg_left hcn hκ.le
  rcases h with ⟨hac, hcb, rfl, rfl⟩ | ⟨hac, rfl, rfl⟩ | ⟨hcb, rfl, rfl⟩
  · have h3 : (a : ℝ) + 1 ≤ c := by exact_mod_cast hac
    have h4 : (c : ℝ) ≤ b := by exact_mod_cast hcb
    have h5 := mul_le_mul_of_nonneg_left h3 hκ.le
    have h6 := mul_le_mul_of_nonneg_left h4 hκ.le
    simp only [Int.cast_zero, mul_zero, add_zero]
    constructor <;> linarith
  · have h3 : (a : ℝ) + 1 ≤ c := by exact_mod_cast hac
    have h5 := mul_le_mul_of_nonneg_left h3 hκ.le
    simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, add_zero]
    constructor <;> linarith
  · have h4 : (c : ℝ) ≤ b := by exact_mod_cast hcb
    have h6 := mul_le_mul_of_nonneg_left h4 hκ.le
    simp only [Int.cast_one, mul_one]
    constructor <;> linarith

/-- An angle within `κ / 2 - w` of `κ c` is at least `w` away from the centre `κ (a + 1/2)` of
the window of every column `a`, and from all its translates by full turns. -/
private theorem window_far {κ w θ : ℝ} (hκ : 0 < κ) (hκn : κ * n ≤ 2 * π) {a c : ℕ}
    (ha : a < n) (hc : c ≤ n) (hθ : |θ - κ * c| ≤ κ / 2 - w) (M : ℤ) :
    w ≤ |θ + 2 * π * M - κ * (a + 1 / 2)| := by
  obtain ⟨hθ1, hθ2⟩ := abs_le.1 hθ
  have han : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
  have hcn : (c : ℝ) ≤ n := by exact_mod_cast hc
  have hxa : 0 ≤ κ * (a : ℝ) := by positivity
  have hxc : 0 ≤ κ * (c : ℝ) := by positivity
  have hxan := mul_le_mul_of_nonneg_left han hκ.le
  have hxcn := mul_le_mul_of_nonneg_left hcn hκ.le
  rcases lt_trichotomy M 0 with hM | rfl | hM
  · have hM' : (M : ℝ) ≤ -1 := by exact_mod_cast (by omega : M ≤ -1)
    have := mul_le_mul_of_nonneg_left hM' (by positivity : (0 : ℝ) ≤ 2 * π)
    refine le_trans ?_ (neg_le_abs _)
    linarith
  · simp only [Int.cast_zero, mul_zero, add_zero]
    by_cases hac : a < c
    · have h3 : (a : ℝ) + 1 ≤ c := by exact_mod_cast hac
      have h5 := mul_le_mul_of_nonneg_left h3 hκ.le
      refine le_trans ?_ (le_abs_self _)
      linarith
    · have h3 : (c : ℝ) ≤ a := by exact_mod_cast not_lt.1 hac
      have h5 := mul_le_mul_of_nonneg_left h3 hκ.le
      refine le_trans ?_ (neg_le_abs _)
      linarith
  · have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have := mul_le_mul_of_nonneg_left hM' (by positivity : (0 : ℝ) ≤ 2 * π)
    refine le_trans ?_ (le_abs_self _)
    linarith

/-- **The rows met near the angle `κ c`.**  If, at an angle `θ` within `κ / 2 - w` of `κ c`, the
`j`-th turn of the component of the column `i` falls between its `q`-th window and the next
one, then the row of the horizontal segment between these windows, which is the row of the `O`
of the `q`-th column of the component, belongs to `rowsBefore c`; and `j = W q` if that column
is on the left of `c`, `j = W q + 1` otherwise. -/
theorem mem_rowsBefore_of_windowAngle_le (G : Diagram n) {κ w : ℝ} (hκ : 0 < κ)
    (hκn : κ * n ≤ 2 * π) (hw : 0 < w) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    {c : ℕ} (hc : c ≤ n) {θ : ℝ} (hθ : |θ - κ * c| ≤ κ / 2 - w) {q j : ℤ}
    (h1 : G.windowAngle κ i W q + w ≤ θ + 2 * π * j)
    (h2 : θ + 2 * π * j ≤ G.windowAngle κ i W (q + 1) - w) :
    G.O ((G.next ^ q) i) ∈ G.rowsBefore c ∧
      j = W q + if (((G.next ^ q) i : Fin n) : ℕ) < c then 0 else 1 := by
  have hne := zpow_add_one_ne G q i
  have hOs : G.O.symm (G.O ((G.next ^ q) i)) = (G.next ^ q) i := G.O.symm_apply_apply _
  have hXs : G.X.symm (G.O ((G.next ^ q) i)) = (G.next ^ (q + 1)) i := by
    rw [next_zpow_add_one]
    rfl
  simp only [windowAngle, hW q] at h1 h2
  rw [rowsBefore, Finset.mem_filter, hOs, hXs]
  set a := (G.next ^ q) i with ha
  set b := (G.next ^ (q + 1)) i with hb
  have h1' : κ * (((a : ℕ) : ℝ) + 1 / 2) + w ≤ θ + 2 * π * ((j - W q : ℤ) : ℝ) := by
    push_cast
    linarith
  have h2' : θ + 2 * π * ((j - W q : ℤ) : ℝ) ≤ κ * (((b : ℕ) : ℝ) + 1 / 2) +
      2 * π * (((if b < a then 1 else 0 : ℤ)) : ℝ) - w := by
    push_cast at h2 ⊢
    linarith
  obtain ⟨hT0, hTΔ, hT1, hT2⟩ := turn_bounds hκ hκn hw b.isLt hc hθ h1' h2'
  by_cases h : b < a
  · rw [if_pos h] at hTΔ hT2
    have h' : (b : ℕ) < (a : ℕ) := h
    rcases (by omega : j - W q = 0 ∨ j - W q = 1) with hT | hT
    · have hac := hT1 hT
      refine ⟨⟨Finset.mem_univ _, Or.inr ⟨h', Or.inl hac⟩⟩, ?_⟩
      rw [if_pos hac]
      omega
    · have hcb := hT2 hT
      refine ⟨⟨Finset.mem_univ _, Or.inr ⟨h', Or.inr hcb⟩⟩, ?_⟩
      rw [if_neg (by omega)]
      omega
  · rw [if_neg h] at hTΔ hT2
    have hT : j - W q = 0 := by omega
    have hac := hT1 hT
    have hcb := hT2 hT
    refine ⟨⟨Finset.mem_univ _, Or.inl ⟨hac, hcb⟩⟩, ?_⟩
    rw [if_pos hac]
    omega

/-- **Every row of `rowsBefore c` is met near the angle `κ c`.**  If the row of the `O` of the
`q`-th column of the component of the column `i` belongs to `rowsBefore c`, then at every angle
`θ` within `κ / 2 - w` of `κ c` the turn `j = W q` (if that column is on the left of `c`) or
`j = W q + 1` (otherwise) of the component falls between its `q`-th window and the next one. -/
theorem windowAngle_le_of_mem_rowsBefore (G : Diagram n) {κ w : ℝ} (hκ : 0 < κ)
    (hκn : κ * n ≤ 2 * π) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    {c : ℕ} (hc : c ≤ n) {θ : ℝ} (hθ : |θ - κ * c| ≤ κ / 2 - w) {q : ℤ}
    (hq : G.O ((G.next ^ q) i) ∈ G.rowsBefore c) :
    G.windowAngle κ i W q + w ≤
        θ + 2 * π * ((W q + if (((G.next ^ q) i : Fin n) : ℕ) < c then 0 else 1 : ℤ) : ℝ) ∧
      θ + 2 * π * ((W q + if (((G.next ^ q) i : Fin n) : ℕ) < c then 0 else 1 : ℤ) : ℝ) ≤
        G.windowAngle κ i W (q + 1) - w := by
  have hOs : G.O.symm (G.O ((G.next ^ q) i)) = (G.next ^ q) i := G.O.symm_apply_apply _
  have hXs : G.X.symm (G.O ((G.next ^ q) i)) = (G.next ^ (q + 1)) i := by
    rw [next_zpow_add_one]
    rfl
  rw [rowsBefore, Finset.mem_filter, hOs, hXs] at hq
  simp only [windowAngle, hW q]
  set a := (G.next ^ q) i with ha
  set b := (G.next ^ (q + 1)) i with hb
  have key : ∀ T Δ : ℤ, ((a : ℕ) < c ∧ c ≤ (b : ℕ) ∧ T = 0 ∧ Δ = 0) ∨
      ((a : ℕ) < c ∧ T = 0 ∧ Δ = 1) ∨ (c ≤ (b : ℕ) ∧ T = 1 ∧ Δ = 1) →
      κ * (((a : ℕ) : ℝ) + 1 / 2) + 2 * π * (W q : ℝ) + w ≤ θ + 2 * π * ((W q + T : ℤ) : ℝ) ∧
        θ + 2 * π * ((W q + T : ℤ) : ℝ) ≤
          κ * (((b : ℕ) : ℝ) + 1 / 2) + 2 * π * ((W q + Δ : ℤ) : ℝ) - w := by
    intro T Δ h
    obtain ⟨h1, h2⟩ := window_bounds_of_turn hκ hκn a.isLt hc hθ h
    push_cast
    constructor <;> linarith
  rcases hq.2 with ⟨hac, hcb⟩ | ⟨hba, hac | hcb⟩
  · have hab : ¬b < a := by
      intro h
      have h' : (b : ℕ) < (a : ℕ) := h
      omega
    rw [if_pos hac, if_neg hab]
    exact key 0 0 (Or.inl ⟨hac, hcb, rfl, rfl⟩)
  · have hab : b < a := hba
    rw [if_pos hac, if_pos hab]
    exact key 0 1 (Or.inr (Or.inl ⟨hac, rfl, rfl⟩))
  · have hab : b < a := hba
    have hac : ¬(a : ℕ) < c := by omega
    rw [if_neg hac, if_pos hab]
    exact key 1 1 (Or.inr (Or.inr ⟨hcb, rfl, rfl⟩))

/-- An angle within `κ / 2 - w` of `κ c`, on any turn, is at least `w` away from the centres of
all windows of a component. -/
theorem le_abs_sub_windowAngle (G : Diagram n) {κ w : ℝ} (hκ : 0 < κ) (hκn : κ * n ≤ 2 * π)
    (i : Fin n) (W : ℤ → ℤ) {c : ℕ} (hc : c ≤ n) {θ : ℝ} (hθ : |θ - κ * c| ≤ κ / 2 - w)
    (j q : ℤ) : w ≤ |θ + 2 * π * j - G.windowAngle κ i W q| := by
  have h := window_far hκ hκn ((G.next ^ q) i).isLt hc hθ (j - W q)
  rw [windowAngle]
  convert h using 2
  push_cast
  ring

/-- A bound that holds on one side of a window persists up to the next angle `y`: if `x ≥ 0` is
at least `w` below the centre `κ (b + 1/2)` of the window of the column `b`, shifted by `M`
turns, then so is every `y ≤ 2π` that satisfies this for `M = 0` whenever `x` does. -/
private theorem add_le_window_of_le {κ w x y : ℝ} (hκ : 0 < κ) (hκn : κ * n ≤ 2 * π) (hw : 0 < w)
    (hwκ : 2 * w < κ) {b : ℕ} (hb : b < n) (hx : 0 ≤ x) (hy : y ≤ 2 * π)
    (h0 : x + w ≤ κ * (b + 1 / 2) → y + w ≤ κ * (b + 1 / 2)) {M : ℤ}
    (h : x + w ≤ κ * (b + 1 / 2) + 2 * π * M) : y + w ≤ κ * (b + 1 / 2) + 2 * π * M := by
  have hbn : (b : ℝ) + 1 ≤ n := by exact_mod_cast hb
  have hxb : 0 ≤ κ * (b : ℝ) := by positivity
  have hxbn := mul_le_mul_of_nonneg_left hbn hκ.le
  rcases lt_trichotomy M 0 with hM | rfl | hM
  · have hM' : (M : ℝ) ≤ -1 := by exact_mod_cast (by omega : M ≤ -1)
    have := mul_le_mul_of_nonneg_left hM' (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  · simp only [Int.cast_zero, mul_zero, add_zero] at h ⊢
    exact h0 h
  · have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have := mul_le_mul_of_nonneg_left hM' (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith

/-- If the angle `κ c` of the column `c`, on the turn `j`, is at least `w` below the centre of
a window of a column other than `c`, then so is the angle `κ (c + 1)` of the next column. -/
theorem add_le_windowAngle_succ (G : Diagram n) {κ w : ℝ} (hκ : 0 < κ) (hκn : κ * n ≤ 2 * π)
    (hw : 0 < w) (hwκ : 2 * w < κ) (i : Fin n) (W : ℤ → ℤ) {c : ℕ} (hc : c < n) {q j : ℤ}
    (hne : (((G.next ^ q) i : Fin n) : ℕ) ≠ c)
    (h : κ * c + 2 * π * j + w ≤ G.windowAngle κ i W q) :
    κ * ((c + 1 : ℕ) : ℝ) + 2 * π * j + w ≤ G.windowAngle κ i W q := by
  rw [windowAngle] at h ⊢
  have hcn : ((c : ℝ) + 1) ≤ n := by exact_mod_cast hc
  have hxcn := mul_le_mul_of_nonneg_left hcn hκ.le
  have key := add_le_window_of_le (x := κ * c) (y := κ * ((c + 1 : ℕ) : ℝ)) hκ hκn hw hwκ
    ((G.next ^ q) i).isLt (by positivity) (by push_cast; linarith) (fun h0 => ?_)
    (M := W q - j) (by push_cast; linarith)
  · push_cast at key ⊢
    linarith
  · have hbc : c < (((G.next ^ q) i : Fin n) : ℕ) := by
      by_contra hcon
      have h1 : ((((G.next ^ q) i : Fin n) : ℕ) : ℝ) + 1 ≤ c := by
        exact_mod_cast (by omega : (((G.next ^ q) i : Fin n) : ℕ) + 1 ≤ c)
      have := mul_le_mul_of_nonneg_left h1 hκ.le
      linarith
    have h1 : ((c : ℝ) + 1) ≤ (((G.next ^ q) i : Fin n) : ℕ) := by exact_mod_cast hbc
    have := mul_le_mul_of_nonneg_left h1 hκ.le
    push_cast
    linarith

/-- If the angle `κ n` after the last column, on the turn `j`, is at least `w` below the centre
of a window, then so is the angle `2π`. -/
theorem add_le_windowAngle_two_pi (G : Diagram n) {κ w : ℝ} (hκ : 0 < κ) (hκn : κ * n ≤ 2 * π)
    (hw : 0 < w) (hwκ : 2 * w < κ) (i : Fin n) (W : ℤ → ℤ) {q j : ℤ}
    (h : κ * n + 2 * π * j + w ≤ G.windowAngle κ i W q) :
    2 * π + 2 * π * j + w ≤ G.windowAngle κ i W q := by
  rw [windowAngle] at h ⊢
  have hbn : ((((G.next ^ q) i : Fin n) : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast ((G.next ^ q) i).isLt
  have hxbn := mul_le_mul_of_nonneg_left hbn hκ.le
  have key := add_le_window_of_le (x := κ * n) (y := 2 * π) hκ hκn hw hwκ
    ((G.next ^ q) i).isLt (by positivity) le_rfl (fun h0 => by linarith)
    (M := W q - j) (by push_cast; linarith)
  push_cast at key
  linarith

/-- At an angle within `κ / 2 - w` of `κ c`, if the horizontal segment along which the turn `j`
of the component runs ends in the column `c`, then the window in which it ends is centred at
the angle `κ (c + 1/2)` of that column, on the turn `j`. -/
theorem windowAngle_add_one_eq (G : Diagram n) {κ w : ℝ} (hκ : 0 < κ) (hκn : κ * n ≤ 2 * π)
    (hw : 0 < w) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    {c : ℕ} (hc : c ≤ n) {θ : ℝ} (hθ : |θ - κ * c| ≤ κ / 2 - w) {q j : ℤ}
    (h1 : G.windowAngle κ i W q + w ≤ θ + 2 * π * j)
    (h2 : θ + 2 * π * j ≤ G.windowAngle κ i W (q + 1) - w)
    (hcol : (((G.next ^ (q + 1)) i : Fin n) : ℕ) = c) :
    G.windowAngle κ i W (q + 1) = κ * (c + 1 / 2) + 2 * π * j := by
  have hj := (mem_rowsBefore_of_windowAngle_le G hκ hκn hw i hW hc hθ h1 h2).2
  have hne := zpow_add_one_ne G q i
  have hW' : W (q + 1) = j := by
    rw [hW q, hj]
    congr 1
    by_cases h : (G.next ^ (q + 1)) i < (G.next ^ q) i
    · have h' : (((G.next ^ (q + 1)) i : Fin n) : ℕ) < (((G.next ^ q) i : Fin n) : ℕ) := h
      rw [if_pos h, if_neg (by omega)]
    · have h' : ¬(((G.next ^ (q + 1)) i : Fin n) : ℕ) < (((G.next ^ q) i : Fin n) : ℕ) := h
      have h'' : (((G.next ^ (q + 1)) i : Fin n) : ℕ) ≠ (((G.next ^ q) i : Fin n) : ℕ) :=
        fun h3 => hne (Fin.ext h3)
      rw [if_neg h, if_pos (by omega)]
  rw [windowAngle, hW', hcol]

/-! ### The angle function of a component -/

/-- The hypotheses on the angle function `Θ` of the component of the column `i` of a grid link
drawn on a cylinder: consecutive columns are `κ` apart and all columns fit in one turn, the
windows have the half-width `w` and the windows of consecutive columns are disjoint, the number
`W q` of turns grows by one along every horizontal segment that runs to the left, the angle
increases strictly, and along the `q`-th vertical segment it stays in the window of the segment,
within `w` of `Grid.Diagram.windowAngle`. -/
structure IsWindowed (G : Diagram n) (κ w : ℝ) (i : Fin n) (W : ℤ → ℤ) (Θ : ℝ → ℝ) : Prop where
  /-- The angle between two consecutive columns is positive. -/
  pos : 0 < κ
  /-- The columns fit in one turn. -/
  mul_le : κ * n ≤ 2 * π
  /-- The windows have positive width. -/
  width_pos : 0 < w
  /-- The windows of consecutive columns are disjoint. -/
  width_lt : 2 * w < κ
  /-- The number of turns grows by one along every horizontal segment that runs to the left. -/
  turns : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0
  /-- The angle increases strictly. -/
  strictMono : StrictMono Θ
  /-- Along the `q`-th vertical segment the angle stays in the window of the segment. -/
  window : ∀ (q : ℤ), ∀ s ∈ Set.Icc (2 * q * (π / Function.minimalPeriod G.next i))
    ((2 * q + 1) * (π / Function.minimalPeriod G.next i)), |Θ s - G.windowAngle κ i W q| < w

namespace IsWindowed

variable {G : Diagram n} {κ w : ℝ} {i : Fin n} {W : ℤ → ℤ} {Θ : ℝ → ℝ}

/-- A point of the component whose angle lies between the `q`-th window and the next one is in
the interior of the `q`-th horizontal segment. -/
theorem mem_horizontal (h : G.IsWindowed κ w i W Θ) {q : ℤ} {s : ℝ}
    (h1 : G.windowAngle κ i W q + w ≤ Θ s) (h2 : Θ s ≤ G.windowAngle κ i W (q + 1) - w) :
    s ∈ Set.Ioo ((2 * q + 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i)) := by
  have he := partLength_pos G i
  set e := π / (Function.minimalPeriod G.next i : ℝ) with hedef
  constructor
  · by_contra hs
    have h3 := h.strictMono.monotone (not_lt.1 hs)
    have h4 := h.window q ((2 * q + 1) * e) ⟨by linarith, le_rfl⟩
    have := (abs_lt.1 h4).2
    linarith
  · by_contra hs
    have h3 := h.strictMono.monotone (not_lt.1 hs)
    have h4 := h.window (q + 1) ((2 * q + 2) * e)
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    have := (abs_lt.1 h4).1
    linarith

/-- A point of the component whose angle is within `κ / 2` of the centre of the `q`-th window
is on the `q`-th vertical segment or in the interior of one of the two horizontal segments next
to it. -/
theorem mem_Ioo_of_abs_sub_le (h : G.IsWindowed κ w i W Θ) {q : ℤ} {s : ℝ}
    (hs : |Θ s - G.windowAngle κ i W q| ≤ κ / 2) :
    s ∈ Set.Ioo ((2 * q - 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i)) := by
  have he := partLength_pos G i
  set e := π / (Function.minimalPeriod G.next i : ℝ) with hedef
  have hg1 := (windowAngle_add_one G h.pos h.mul_le i h.turns (q - 1)).1
  rw [sub_add_cancel] at hg1
  have hg2 := (windowAngle_add_one G h.pos h.mul_le i h.turns q).1
  have hw := h.width_lt
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  constructor
  · by_contra hs'
    have h3 := h.strictMono.monotone (not_lt.1 hs')
    have h4 := h.window (q - 1) ((2 * q - 1) * e)
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    have := (abs_lt.1 h4).2
    linarith
  · by_contra hs'
    have h3 := h.strictMono.monotone (not_lt.1 hs')
    have h4 := h.window (q + 1) ((2 * q + 2) * e)
      ⟨by push_cast; linarith, by push_cast; linarith⟩
    have := (abs_lt.1 h4).1
    linarith

/-- A point of the component whose angle is at least `w` away from the centres of all windows
lies between two consecutive windows. -/
theorem exists_horizontal (h : G.IsWindowed κ w i W Θ) {s : ℝ}
    (hs : ∀ q : ℤ, w ≤ |Θ s - G.windowAngle κ i W q|) :
    ∃ q : ℤ, G.windowAngle κ i W q + w ≤ Θ s ∧ Θ s ≤ G.windowAngle κ i W (q + 1) - w := by
  have he := partLength_pos G i
  set e := π / (Function.minimalPeriod G.next i : ℝ) with hedef
  have hvert : ∀ q : ℤ, s ∈ Set.Icc (2 * q * e) ((2 * q + 1) * e) → False := fun q hq =>
    absurd (h.window q s hq) (not_lt.2 (hs q))
  obtain ⟨q, rfl | hq | rfl | hq⟩ := exists_part he s
  · exact (hvert q ⟨le_rfl, by linarith⟩).elim
  · exact (hvert q ⟨hq.1.le, hq.2.le⟩).elim
  · exact (hvert q ⟨by linarith, le_rfl⟩).elim
  · refine ⟨q, ?_, ?_⟩
    · have h3 := h.strictMono hq.1
      have h4 := h.window q ((2 * q + 1) * e) ⟨by linarith, le_rfl⟩
      have h5 := (abs_lt.1 h4).1
      rcases le_abs'.1 (hs q) with h6 | h6
      · linarith
      · linarith
    · have h3 := h.strictMono hq.2
      have h4 := h.window (q + 1) ((2 * q + 2) * e)
        ⟨by push_cast; linarith, by push_cast; linarith⟩
      have h5 := (abs_lt.1 h4).2
      rcases le_abs'.1 (hs (q + 1)) with h6 | h6
      · linarith
      · linarith

/-- At an angle within `κ / 2 - w` of `κ c`, every turn of the component falls between two
consecutive windows. -/
theorem exists_horizontal_of_abs_sub_le (h : G.IsWindowed κ w i W Θ) {c : ℕ} (hc : c ≤ n)
    {θ : ℝ} (hθ : |θ - κ * c| ≤ κ / 2 - w) {j : ℤ} {s : ℝ} (hs : Θ s = θ + 2 * π * j) :
    ∃ q : ℤ, G.windowAngle κ i W q + w ≤ θ + 2 * π * j ∧
      θ + 2 * π * j ≤ G.windowAngle κ i W (q + 1) - w := by
  rw [← hs]
  refine h.exists_horizontal fun q => ?_
  rw [hs]
  exact le_abs_sub_windowAngle G h.pos h.mul_le i W hc hθ j q

end IsWindowed

/-! ### Every row is met once -/

/-- The number of turns grows by `N (W p - W 0)` in `N` periods `p` of the component. -/
theorem turns_add_mul (G : Diagram n) (i : Fin n) {W : ℤ → ℤ}
    (hW : ∀ q, W (q + 1) = W q + if (G.next ^ (q + 1)) i < (G.next ^ q) i then 1 else 0)
    (q N : ℤ) : W (q + Function.minimalPeriod G.next i * N) =
      W q + N * (W (Function.minimalPeriod G.next i) - W 0) := by
  induction N using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h := turns_add G i hW (q + Function.minimalPeriod G.next i * k)
    rw [ih] at h
    rw [show q + (Function.minimalPeriod G.next i : ℤ) * ((k : ℤ) + 1) =
      q + Function.minimalPeriod G.next i * k + Function.minimalPeriod G.next i by ring, h]
    ring
  | pred k ih =>
    have h := turns_add G i hW (q + Function.minimalPeriod G.next i * (-(k : ℤ) - 1))
    rw [show q + (Function.minimalPeriod G.next i : ℤ) * (-(k : ℤ) - 1) +
      Function.minimalPeriod G.next i = q + Function.minimalPeriod G.next i * (-(k : ℤ)) by ring,
      ih] at h
    linarith

variable {l : ℕ}

/-- **A row is met at most once near the angle `κ c`.**  If, at an angle within `κ / 2 - w` of
`κ c`, the turn `j` of the component `k` and the turn `j'` of the component `k'` both run along
the same row, with `j` and `j'` among the turns that the components make in one period, then
`k = k'` and `j = j'`. -/
theorem eq_of_windowAngle_le (G : Diagram n) {start : Fin l → Fin n}
    (hstart : Function.Injective (G.comp ∘ start)) {κ w : ℝ} (hκ : 0 < κ)
    (hκn : κ * n ≤ 2 * π) (hw : 0 < w) {W : Fin l → ℤ → ℤ}
    (hW : ∀ k q, W k (q + 1) = W k q +
      if (G.next ^ (q + 1)) (start k) < (G.next ^ q) (start k) then 1 else 0)
    {c : ℕ} (hc : c ≤ n) {θ : ℝ} (hθ : |θ - κ * c| ≤ κ / 2 - w) {k k' : Fin l}
    {q q' j j' : ℤ} (h1 : G.windowAngle κ (start k) (W k) q + w ≤ θ + 2 * π * j)
    (h2 : θ + 2 * π * j ≤ G.windowAngle κ (start k) (W k) (q + 1) - w)
    (h1' : G.windowAngle κ (start k') (W k') q' + w ≤ θ + 2 * π * j')
    (h2' : θ + 2 * π * j' ≤ G.windowAngle κ (start k') (W k') (q' + 1) - w)
    (hrow : G.O ((G.next ^ q) (start k)) = G.O ((G.next ^ q') (start k')))
    (hj : 0 ≤ j) (hjd : j < W k (Function.minimalPeriod G.next (start k)) - W k 0)
    (hj' : 0 ≤ j') (hjd' : j' < W k' (Function.minimalPeriod G.next (start k')) - W k' 0) :
    k = k' ∧ j = j' := by
  have hcol := G.O.injective hrow
  obtain ⟨rfl, N, hN⟩ := eq_of_zpow_eq hstart hcol
  refine ⟨rfl, ?_⟩
  have e1 := (mem_rowsBefore_of_windowAngle_le G hκ hκn hw (start k) (hW k) hc hθ h1 h2).2
  have e2 := (mem_rowsBefore_of_windowAngle_le G hκ hκn hw (start k) (hW k) hc hθ h1' h2').2
  rw [hcol] at e1
  have e3 := turns_add_mul G (start k) (hW k) q' N
  rw [show q' + (Function.minimalPeriod G.next (start k) : ℤ) * N = q by linarith] at e3
  set D := W k (Function.minimalPeriod G.next (start k)) - W k 0 with hD
  have e4 : j - j' = N * D := by
    rw [e1, e2, e3]
    ring
  rcases lt_trichotomy N 0 with hN0 | rfl | hN0
  · have h5 : N * D ≤ -1 * D :=
      mul_le_mul_of_nonneg_right (by omega : N ≤ -1) (by omega : 0 ≤ D)
    omega
  · omega
  · have h5 : 1 * D ≤ N * D :=
      mul_le_mul_of_nonneg_right (by omega : 1 ≤ N) (by omega : 0 ≤ D)
    omega

/-- **Every row of `rowsBefore c` is met near the angle `κ c`.**  At an angle within
`κ / 2 - w` of `κ c`, every row of `rowsBefore c` is run along by some component, on one of the
turns that the component makes in one period. -/
theorem exists_windowAngle_le_of_mem_rowsBefore (G : Diagram n) {start : Fin l → Fin n}
    (hstart : Function.Surjective (G.comp ∘ start)) {κ w : ℝ} (hκ : 0 < κ)
    (hκn : κ * n ≤ 2 * π) {W : Fin l → ℤ → ℤ}
    (hW : ∀ k q, W k (q + 1) = W k q +
      if (G.next ^ (q + 1)) (start k) < (G.next ^ q) (start k) then 1 else 0)
    (hD : ∀ k, 0 < W k (Function.minimalPeriod G.next (start k)) - W k 0)
    {c : ℕ} (hc : c ≤ n) {θ : ℝ} (hθ : |θ - κ * c| ≤ κ / 2 - w) {ρ : Fin n}
    (hρ : ρ ∈ G.rowsBefore c) :
    ∃ (k : Fin l) (q j : ℤ), G.O ((G.next ^ q) (start k)) = ρ ∧ 0 ≤ j ∧
      j < W k (Function.minimalPeriod G.next (start k)) - W k 0 ∧
      G.windowAngle κ (start k) (W k) q + w ≤ θ + 2 * π * j ∧
      θ + 2 * π * j ≤ G.windowAngle κ (start k) (W k) (q + 1) - w := by
  obtain ⟨k, hk⟩ := hstart (G.comp (G.O.symm ρ))
  obtain ⟨q₀, hq₀⟩ := G.comp_eq_comp_iff.1 hk
  set p : ℤ := (Function.minimalPeriod G.next (start k) : ℤ) with hp
  set D := W k (Function.minimalPeriod G.next (start k)) - W k 0 with hDdef
  set j₀ : ℤ := W k q₀ + if ((G.O.symm ρ : Fin n) : ℕ) < c then 0 else 1 with hj₀
  have hcol : (G.next ^ (q₀ - p * (j₀ / D))) (start k) = G.O.symm ρ := by
    rw [← hq₀]
    exact (zpow_apply_eq_iff G.next (start k) _ _).2 ⟨-(j₀ / D), by ring⟩
  have hWq : W k (q₀ - p * (j₀ / D)) = W k q₀ - j₀ / D * D := by
    have := turns_add_mul G (start k) (hW k) q₀ (-(j₀ / D))
    rw [show q₀ + (Function.minimalPeriod G.next (start k) : ℤ) * -(j₀ / D) =
      q₀ - p * (j₀ / D) by ring] at this
    rw [this]
    ring
  have hrow : G.O ((G.next ^ (q₀ - p * (j₀ / D))) (start k)) = ρ := by
    rw [hcol, Equiv.apply_symm_apply]
  have hmem : G.O ((G.next ^ (q₀ - p * (j₀ / D))) (start k)) ∈ G.rowsBefore c := by
    rw [hrow]
    exact hρ
  have key := windowAngle_le_of_mem_rowsBefore G hκ hκn (start k) (hW k) hc hθ hmem
  rw [hcol, hWq] at key
  have hj : j₀ % D = W k q₀ - j₀ / D * D + if ((G.O.symm ρ : Fin n) : ℕ) < c then 0 else 1 := by
    rw [Int.emod_def, hj₀]
    ring
  rw [← hj] at key
  exact ⟨k, q₀ - p * (j₀ / D), j₀ % D, hrow, Int.emod_nonneg _ (hD k).ne',
    Int.emod_lt_of_pos _ (hD k), key.1, key.2⟩

/-! ### The standard curve around a vertical segment -/

/-- Along the `q`-th vertical segment and the two horizontal segments next to it, the row
coordinate of the standard curve moves from the row of the `X` to the row of the `O` of the
`q`-th column along the smooth transition. -/
theorem gridCurve_apply_one_of_mem_Icc (G : Diagram n) (i : Fin n) (q : ℤ) {s : ℝ}
    (hs : s ∈ Set.Icc ((2 * q - 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i))) :
    G.gridCurve i s 1 = 1 / 2 + (G.X ((G.next ^ q) i) : ℕ) +
      (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
        smoothTransition (s / (π / Function.minimalPeriod G.next i) - 2 * q) := by
  have he := partLength_pos G i
  set e := π / (Function.minimalPeriod G.next i : ℝ) with hedef
  have h1 : 2 * (q : ℝ) - 1 ≤ s / e := (le_div_iff₀ he).2 hs.1
  have h2 : s / e ≤ 2 * q + 2 := (div_le_iff₀ he).2 hs.2
  show 1 / 2 + Real.stair (fun q => ((G.X ((G.next ^ q) i) : ℕ) : ℝ)) (s / e + 1) = _
  rw [Real.stair_eq _ (q := q) (by linarith) (by linarith), X_zpow G (q + 1),
    add_sub_cancel_right, show s / e + 1 - 2 * (q : ℝ) - 1 = s / e - 2 * q by ring]
  ring

/-- Near the `q`-th vertical segment, wherever the standard curve is neither in the row of the
`X` nor in the row of the `O` of the `q`-th column, it is above the plane. -/
theorem gridCurve_apply_two_pos_of_ne (G : Diagram n) (i : Fin n) (q : ℤ) {s : ℝ}
    (hs : s ∈ Set.Ioo ((2 * q - 1) * (π / Function.minimalPeriod G.next i))
      ((2 * q + 2) * (π / Function.minimalPeriod G.next i)))
    (hX : G.gridCurve i s 1 ≠ (G.X ((G.next ^ q) i) : ℕ) + 1 / 2)
    (hO : G.gridCurve i s 1 ≠ (G.O ((G.next ^ q) i) : ℕ) + 1 / 2) :
    0 < G.gridCurve i s 2 := by
  have he := partLength_pos G i
  set e := π / (Function.minimalPeriod G.next i : ℝ) with hedef
  by_cases h1 : s ≤ 2 * q * e
  · exfalso
    apply hX
    rw [X_zpow G q i]
    exact gridCurve_apply_one G i (q - 1)
      ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩
  by_cases h2 : (2 * q + 1) * e ≤ s
  · exact (hO (gridCurve_apply_one G i q ⟨h2, hs.2.le⟩)).elim
  · exact gridCurve_apply_two_pos G i q ⟨not_le.1 h1, not_le.1 h2⟩

/-- The row coordinate of the standard curve is smaller than the grid number. -/
theorem gridCurve_apply_one_lt (G : Diagram n) (i : Fin n) (s : ℝ) : G.gridCurve i s 1 < n := by
  set τ := s / (π / (Function.minimalPeriod G.next i : ℝ)) + 1 with hτ
  show 1 / 2 + Real.stair (fun q => ((G.X ((G.next ^ q) i) : ℕ) : ℝ)) τ < n
  have h1 : 2 * ((⌊τ / 2⌋ : ℤ) : ℝ) ≤ τ := by
    have := Int.floor_le (τ / 2)
    linarith
  have h2 : τ ≤ 2 * ((⌊τ / 2⌋ : ℤ) : ℝ) + 3 := by
    have := Int.lt_floor_add_one (τ / 2)
    linarith
  rw [Real.stair_eq _ h1 h2]
  set t := smoothTransition (τ - 2 * ((⌊τ / 2⌋ : ℤ) : ℝ) - 1) with ht
  have ht0 : 0 ≤ t := smoothTransition.nonneg _
  have ht1 : t ≤ 1 := smoothTransition.le_one _
  have ha : ((G.X ((G.next ^ ⌊τ / 2⌋) i) : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast (G.X ((G.next ^ ⌊τ / 2⌋) i)).isLt
  have hb : ((G.X ((G.next ^ (⌊τ / 2⌋ + 1)) i) : ℕ) : ℝ) + 1 ≤ n := by
    exact_mod_cast (G.X ((G.next ^ (⌊τ / 2⌋ + 1)) i)).isLt
  nlinarith [mul_nonneg ht0 (sub_nonneg.2 hb), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 ha)]

end Diagram

end Grid
