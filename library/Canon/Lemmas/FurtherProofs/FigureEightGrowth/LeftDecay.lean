import Canon.Lemmas.FurtherProofs.FigureEightGrowth.NearSolution

/-!
# Decay before the turning point

Before the turning point the near solutions of the recursion of the figure-eight knot are convex, so
that a bounded near solution is small away from the turning point.

## Main results

* `FurtherProofs.FigureEight.IsNearSolution.abs_mul_cube_le`
-/

open Real

namespace FurtherProofs.FigureEight

/-- The bound that results from quadratic growth over a quarter of the distance. -/
theorem mul_cube_le_of_growth {x B : ℝ} {n k h : ℕ} (hn : 0 < n) (hk : 16 ≤ k) (hh : k ≤ 4 * h + 3)
    (hx : 0 ≤ x) (hxB : x + (k : ℝ) / (10 * n) * x * (h * (h - 1)) / 8 ≤ B) :
    x * k ^ 3 ≤ 5000 * B * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hh' : (k : ℝ) ≤ 4 * h + 3 := by exact_mod_cast hh
  have h1 : (k : ℝ) ^ 2 / 36 ≤ h * (h - 1) := by nlinarith
  have h2 : (k : ℝ) / (10 * n) * x * ((k : ℝ) ^ 2 / 36) ≤
      (k : ℝ) / (10 * n) * x * (h * (h - 1)) := by
    gcongr
  have h3 : (k : ℝ) / (10 * n) * x * ((k : ℝ) ^ 2 / 36) = x * k ^ 3 / (360 * n) := by
    field_simp; ring
  have h4 : x * k ^ 3 / (360 * n) ≤ 8 * B := by rw [← h3]; linarith
  rw [div_le_iff₀ (by positivity)] at h4
  have hB : 0 ≤ B := by
    refine le_trans ?_ hxB
    have : 0 ≤ (h : ℝ) * (h - 1) := le_trans (by positivity) h1
    positivity
  nlinarith

/-- A nonnegative value of a bounded near solution before the turning point is small. -/
theorem IsNearSolution.mul_cube_le {θ : ℝ} {u : ℕ → ℝ} {n l k : ℕ} {B : ℝ}
    (hu : IsNearSolution θ u) (h : 6 * n * θ = π) (hn : 4 ≤ n) (hB1 : 1 ≤ B)
    (hB : ∀ j ≤ 2 * n, u j ≤ B) (hl : n ≤ l) (hk : l + k = 2 * n) (h16 : 16 ≤ k) (h0 : 0 ≤ u l) :
    u l * k ^ 3 ≤ 5000 * B * n := by
  have hθ := mesh_pos (by omega) h
  have hθn := mesh_lt h
  have hn0 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
  have hk0 : (16 : ℝ) ≤ k := by exact_mod_cast h16
  have hsin : ∀ j : ℕ, n ≤ 2 * j → j ≤ 2 * n → 1 / 2 ≤ sin ((2 * j + 1) * θ) :=
    fun j h1 h2 => half_le_sin h (by omega) h1 (by omega)
  have hsin0 : ∀ j : ℕ, n ≤ 2 * j → j ≤ 2 * n → sin ((2 * j + 1) * θ) ≠ 0 :=
    fun j h1 h2 => (lt_of_lt_of_le (by norm_num) (hsin j h1 h2)).ne'
  rcases le_or_gt (2 * (24 * θ ^ 2)) ((k : ℝ) / (10 * n) * u l) with hq | hq
  · rcases le_or_gt 0 (slope θ u l) with hs | hs
    · have key := quadratic_growth (a := fun i => u (l + i)) (b := fun i => slope θ u (l + i))
        (s := fun i => sin ((2 * (l + i : ℕ) + 1) * θ)) (h := k / 4) (q := (k : ℝ) / (10 * n))
        (e := 24 * θ ^ 2) (fun i hi => add_slope u (hsin0 (l + i) (by omega) (by omega)))
        (fun i hi => hsin (l + i) (by omega) (by omega)) ?_ h0 hs (by positivity) hq le_rfl
      · refine mul_cube_le_of_growth (by omega) h16 (h := k / 4) (by omega) h0
          (key.1.trans (hB _ (by omega)))
      · intro i hi ha
        obtain ⟨η, h1, h2⟩ := hu.exists_slope_error (l + i) (hsin0 _ (by omega) (by omega))
          (hsin0 _ (by omega) (by omega))
        have h3 := bend_ge (k := k) h (by omega) (by omega) (show n ≤ 2 * (l + i) by omega)
          (by omega)
        have h4 := mul_le_mul_of_nonneg_right h3 ha
        have h5 := (abs_le.1 h1).1
        simp only [← add_assoc] at h4 ⊢
        linarith
    · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      have hs' : 0 ≤ -slope θ u l' := by
        obtain ⟨η, h1, h2⟩ := hu.exists_slope_error l' (hsin0 l' (by omega) (by omega))
          (hsin0 (l' + 1) (by omega) (by omega))
        have h3 := bend_ge (k := k) h (by omega) (by omega) (show n ≤ 2 * l' by omega) (by omega)
        have h4 := mul_le_mul_of_nonneg_right h3 h0
        have h5 := (abs_le.1 h1).1
        have h6 : 0 ≤ θ ^ 2 := sq_nonneg θ
        linarith
      have key := quadratic_growth (a := fun i => u (l' + 1 - i))
        (b := fun i => -slope θ u (l' - i)) (s := fun i => sin ((2 * (l' - i : ℕ) + 1) * θ))
        (h := k / 4) (q := (k : ℝ) / (10 * n)) (e := 24 * θ ^ 2) ?_
        (fun i hi => hsin (l' - i) (by omega) (by omega)) ?_ h0 hs'
        (by positivity) hq le_rfl
      · refine mul_cube_le_of_growth (by omega) h16 (h := k / 4) (by omega) h0
          (key.1.trans (hB _ (by omega)))
      · intro i hi
        have h1 := add_slope u (hsin0 (l' - i) (by omega) (by omega))
        rw [show l' - i + 1 = l' + 1 - i by omega] at h1
        simp only [show l' + 1 - (i + 1) = l' - i by omega]
        linarith
      · intro i hi ha
        obtain ⟨j, hj⟩ : ∃ j, l' - i = j + 1 := ⟨l' - i - 1, by omega⟩
        obtain ⟨η, h1, h2⟩ := hu.exists_slope_error j (hsin0 j (by omega) (by omega))
          (hsin0 (j + 1) (by omega) (by omega))
        have h3 := bend_ge (k := k) h (by omega) (by omega) (show n ≤ 2 * j by omega) (by omega)
        simp only [show l' + 1 - (i + 1) = j + 1 by omega, show l' - (i + 1) = j by omega,
          hj] at ha ⊢
        have h4 := mul_le_mul_of_nonneg_right h3 ha
        have h5 := (abs_le.1 h1).1
        linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hq
    have h1 : θ ^ 2 * n ^ 2 ≤ 3 / 10 := by
      have := mul_pos hθ (by linarith : (0 : ℝ) < n)
      nlinarith
    have h2 : u l * k ^ 3 = k * u l * k ^ 2 := by ring
    have h3 : k * u l * k ^ 2 ≤ 2 * (24 * θ ^ 2) * (10 * n) * n ^ 2 := by gcongr
    have h4 : 2 * (24 * θ ^ 2) * (10 * n) * (n : ℝ) ^ 2 = 480 * (θ ^ 2 * n ^ 2) * n := by ring
    have h5 : 480 * (θ ^ 2 * n ^ 2) * n ≤ 480 * (3 / 10) * (n : ℝ) := by gcongr
    nlinarith

/-- **Decay before the turning point**: at the distance `k` a near solution bounded by `B` has size
at most `B n / k ^ 3`, up to a constant. -/
theorem IsNearSolution.abs_mul_cube_le {θ : ℝ} {u : ℕ → ℝ} {n l k : ℕ} {B : ℝ}
    (hu : IsNearSolution θ u) (h : 6 * n * θ = π) (hn : 4 ≤ n) (hB1 : 1 ≤ B)
    (hB : ∀ j ≤ 2 * n, |u j| ≤ B) (hl : n ≤ l) (hk : l + k = 2 * n) :
    |u l| * k ^ 3 ≤ 5000 * B * n := by
  rcases Nat.lt_or_ge k 16 with h16 | h16
  · have h1 : (k : ℝ) ^ 3 ≤ 16 ^ 3 := by
      have : (k : ℝ) ≤ 16 := by exact_mod_cast h16.le
      gcongr
    have h2 : |u l| * k ^ 3 ≤ B * 16 ^ 3 :=
      mul_le_mul (hB l (by omega)) h1 (by positivity) (by linarith)
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  · rcases le_total 0 (u l) with h0 | h0
    · rw [abs_of_nonneg h0]
      exact hu.mul_cube_le h hn hB1 (fun j hj => (le_abs_self _).trans (hB j hj)) hl hk h16 h0
    · rw [abs_of_nonpos h0]
      exact hu.neg.mul_cube_le h hn hB1 (fun j hj => (neg_le_abs _).trans (hB j hj)) hl hk h16
        (neg_nonneg.2 h0)

end FurtherProofs.FigureEight
