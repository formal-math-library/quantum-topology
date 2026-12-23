import Canon.Lemmas.FurtherProofs.FigureEightGrowth.LeftDecay
import Canon.Lemmas.FurtherProofs.FigureEightGrowth.RightDecay
import Mathlib.Analysis.PSeries

/-!
# The peak of a near solution at the turning point

A bounded near solution of the recursion of the figure-eight knot decays on both sides of the
turning point, so that its mass is concentrated on a number of colours of the order of the cube root
of the level.  Near its maximum it changes slowly, so that the peak is not narrower than that.

## Main results

* `FurtherProofs.FigureEight.IsNearSolution.decay`: the decay on both sides.
* `FurtherProofs.FigureEight.IsNearSolution.sum_pow_le`: the mass of the peak.
* `FurtherProofs.FigureEight.IsNearSolution.half_le_near_max`: the width of the peak.
-/

open Real Finset

namespace FurtherProofs.FigureEight

/-- **Decay on both sides of the turning point**: a near solution bounded by `B` has size at most
`B (N / |l - 2 n|) ^ (1/8)` at the colour `l`, up to a constant, where `N ^ 3` is about `n`. -/
theorem IsNearSolution.decay {θ : ℝ} {u : ℕ → ℝ} {n N l : ℕ} {B : ℝ}
    (hu : IsNearSolution θ u) (h : 6 * n * θ = π) (hN : 64 ≤ N) (hNn : N ^ 3 ≤ n)
    (hnN : n ≤ 2 * N ^ 3) (hB1 : 1 ≤ B) (hB : ∀ j ≤ 3 * n, |u j| ≤ B) (h1 : n ≤ l)
    (h2 : l ≤ 3 * n) :
    u l ^ 16 * ((l : ℝ) - 2 * n) ^ 2 ≤ 10 ^ 43 * B ^ 16 * N ^ 2 := by
  have hN0 : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 64 ≤ n := hN.trans ((Nat.le_self_pow (by norm_num) N).trans hNn)
  have hnN' : (n : ℝ) ≤ 2 * (N : ℝ) ^ 3 := by exact_mod_cast hnN
  have hl := hB l h2
  have hBN : 0 ≤ B ^ 16 * (N : ℝ) ^ 2 := by positivity
  have e16 : u l ^ 16 = |u l| ^ 16 := (Even.pow_abs (by decide) _).symm
  rcases Nat.lt_or_ge l (2 * n) with h3 | h3
  · obtain ⟨k, hk⟩ : ∃ k, l + k = 2 * n := ⟨2 * n - l, by omega⟩
    have hk' : (l : ℝ) - 2 * n = -k := by
      have : (l : ℝ) + k = 2 * n := by exact_mod_cast hk
      linarith
    have key := hu.abs_mul_cube_le h (by omega) hB1 (fun j hj => hB j (by omega)) h1 hk
    rw [hk', neg_sq, e16]
    rcases Nat.lt_or_ge N k with h4 | h4
    · have h4' : (N : ℝ) ≤ k := by exact_mod_cast h4.le
      have h5 : |u l| * (k : ℝ) ^ 2 * N ≤ 10000 * B * (N : ℝ) ^ 2 * N := by
        calc |u l| * (k : ℝ) ^ 2 * N ≤ |u l| * (k : ℝ) ^ 2 * k := by gcongr
          _ = |u l| * k ^ 3 := by ring
          _ ≤ 5000 * B * n := key
          _ ≤ 5000 * B * (2 * (N : ℝ) ^ 3) := by gcongr
          _ = _ := by ring
      have h6 := le_of_mul_le_mul_right h5 (by linarith)
      calc |u l| ^ 16 * (k : ℝ) ^ 2 = |u l| ^ 15 * (|u l| * (k : ℝ) ^ 2) := by ring
        _ ≤ B ^ 15 * (10000 * B * (N : ℝ) ^ 2) := by gcongr
        _ = 10000 * (B ^ 16 * (N : ℝ) ^ 2) := by ring
        _ ≤ _ := by norm_num; linarith
    · have h4' : (k : ℝ) ≤ N := by exact_mod_cast h4
      calc |u l| ^ 16 * (k : ℝ) ^ 2 ≤ B ^ 16 * (N : ℝ) ^ 2 := by gcongr
        _ ≤ _ := by norm_num; linarith
  · obtain ⟨m, rfl⟩ : ∃ m, l = 2 * n + m := ⟨l - 2 * n, by omega⟩
    have hm' : ((2 * n + m : ℕ) : ℝ) - 2 * n = m := by push_cast; ring
    rw [hm']
    rcases Nat.lt_or_ge m (4 * N) with h4 | h4
    · have h4' : (m : ℝ) ≤ 4 * N := by exact_mod_cast h4.le
      rw [e16]
      calc |u (2 * n + m)| ^ 16 * (m : ℝ) ^ 2 ≤ B ^ 16 * (4 * (N : ℝ)) ^ 2 := by gcongr
        _ ≤ _ := by norm_num; linarith
    · exact hu.right_decay h hN hNn hnN hB1 hB h4 (by omega)

/-- The sum of a bounded function that decays like the inverse square beyond `N`. -/
theorem sum_le_of_decay {f : ℕ → ℝ} {n N : ℕ} {a C : ℝ} (hN : 1 ≤ N) (ha : 0 ≤ a) (hC : 1 ≤ C)
    (h1 : ∀ k ≤ n, f k ≤ a) (h2 : ∀ k ≤ n, f k * k ^ 2 ≤ C * a * N ^ 2) :
    ∑ k ∈ range (n + 1), f k ≤ 4 * C * a * N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [← sum_filter_add_sum_filter_not (range (n + 1)) (· ≤ N)]
  have s1 : ∑ k ∈ range (n + 1) with k ≤ N, f k ≤ 2 * N * a := by
    calc ∑ k ∈ range (n + 1) with k ≤ N, f k ≤ #{k ∈ range (n + 1) | k ≤ N} • a :=
          sum_le_card_nsmul _ _ _ fun k hk => h1 k (by
            have := mem_range.1 (mem_filter.1 hk).1
            omega)
      _ ≤ (N + 1 : ℕ) • a := by
          refine nsmul_le_nsmul_left ha ?_
          rw [← card_range (N + 1)]
          refine card_le_card fun k hk => ?_
          have := (mem_filter.1 hk).2
          simp only [mem_range]
          omega
      _ = ((N : ℝ) + 1) * a := by rw [nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := by gcongr; linarith
  have s2 : ∑ k ∈ range (n + 1) with ¬ k ≤ N, f k ≤ 2 * C * a * N := by
    calc ∑ k ∈ range (n + 1) with ¬ k ≤ N, f k
        ≤ ∑ k ∈ range (n + 1) with ¬ k ≤ N, C * a * N ^ 2 * ((k : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum fun k hk => ?_
          have h3 := mem_filter.1 hk
          have h4 : k ≤ n := by have := mem_range.1 h3.1; omega
          have h5 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          exact h2 k h4
      _ ≤ ∑ k ∈ Ioo N (n + 1), C * a * N ^ 2 * ((k : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => by positivity
          have h3 := mem_filter.1 hk
          have := mem_range.1 h3.1
          rw [mem_Ioo]
          omega
      _ ≤ C * a * N ^ 2 * (2 / (N + 1)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le _ _) (by positivity)
      _ ≤ C * a * N ^ 2 * (2 / N) := by gcongr; linarith
      _ = _ := by field_simp
  have : 2 * N * a ≤ 2 * C * a * N := by
    have : 1 * (2 * N * a) ≤ C * (2 * N * a) := by gcongr
    linarith
  linarith

/-- The sum of the sixteenth powers of a bounded near solution is at most the contribution of `N`
colours, up to a constant. -/
theorem IsNearSolution.sum_pow_le {θ : ℝ} {u : ℕ → ℝ} {n N : ℕ} {B : ℝ}
    (hu : IsNearSolution θ u) (h : 6 * n * θ = π) (hN : 64 ≤ N) (hNn : N ^ 3 ≤ n)
    (hnN : n ≤ 2 * N ^ 3) (hB1 : 1 ≤ B) (hB : ∀ j ≤ 3 * n, |u j| ≤ B) :
    ∑ j ∈ range (2 * n + 1), u (n + j) ^ 16 ≤ 10 ^ 44 * B ^ 16 * N := by
  have hle : ∀ l ≤ 3 * n, u l ^ 16 ≤ B ^ 16 := fun l hl => by
    rw [← Even.pow_abs (by decide)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB l hl) 16
  have s1 := sum_le_of_decay (f := fun k => u (2 * n + k) ^ 16) (n := n) (N := N) (a := B ^ 16)
    (C := 10 ^ 43) (by omega) (by positivity) (by norm_num) (fun k hk => hle _ (by omega))
    (fun k hk => by
      have := hu.decay h hN hNn hnN hB1 hB (by omega : n ≤ 2 * n + k) (by omega)
      rwa [show ((2 * n + k : ℕ) : ℝ) - 2 * n = k by push_cast; ring] at this)
  have s2 := sum_le_of_decay (f := fun k => u (2 * n - k) ^ 16) (n := n) (N := N) (a := B ^ 16)
    (C := 10 ^ 43) (by omega) (by positivity) (by norm_num) (fun k hk => hle _ (by omega))
    (fun k hk => by
      have := hu.decay h hN hNn hnN hB1 hB (by omega : n ≤ 2 * n - k) (by omega)
      rwa [show ((2 * n - k : ℕ) : ℝ) - 2 * n = -k by
        rw [Nat.cast_sub (by omega)]; push_cast; ring, neg_sq] at this)
  have e : ∑ j ∈ range n, u (n + j) ^ 16 ≤ ∑ k ∈ range (n + 1), u (2 * n - k) ^ 16 := by
    rw [← sum_range_reflect, sum_range_succ']
    refine le_add_of_le_of_nonneg (sum_le_sum fun k hk => ?_) (by positivity)
    have := mem_range.1 hk
    rw [show n + (n - 1 - k) = 2 * n - (k + 1) by omega]
  rw [show 2 * n + 1 = n + (n + 1) by ring, sum_range_add]
  simp only [show ∀ x, n + (n + x) = 2 * n + x by intro x; ring]
  have hBN : 0 ≤ B ^ 16 * (N : ℝ) := by positivity
  norm_num at s1 s2 ⊢
  linarith

/-- A near solution is at least half of its maximum on a range of about `N` colours after the
maximum. -/
theorem IsNearSolution.half_le_near_max {θ : ℝ} {u : ℕ → ℝ} {n N l : ℕ} {B : ℝ}
    (hu : IsNearSolution θ u) (h : 6 * n * θ = π) (hN : 10 ^ 40 ≤ N) (hNn : N ^ 3 ≤ n)
    (hB1 : 1 ≤ B) (hB : ∀ j ≤ 3 * n, |u j| ≤ B) (hl : u l = B)
    (h1 : 2 * n ≤ l + 10 ^ 22 * N) (h2 : l ≤ 2 * n + 10 ^ 22 * N) {i : ℕ} (hi : 10 ^ 13 * i ≤ N) :
    B / 2 ≤ u (l + i) := by
  have hnN : 10 ^ 80 * N ≤ n := by
    refine le_trans ?_ hNn
    have := Nat.mul_le_mul (Nat.mul_le_mul hN hN) (le_refl N)
    calc 10 ^ 80 * N = 10 ^ 40 * 10 ^ 40 * N := by ring
      _ ≤ N * N * N := this
      _ = N ^ 3 := by ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNn' : (N : ℝ) ^ 3 ≤ n := by exact_mod_cast hNn
  obtain ⟨k, hk⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  have hs : ∀ j, n ≤ 2 * j → 2 * j + 1 ≤ 5 * n → 1 / 2 ≤ sin ((2 * j + 1) * θ) :=
    fun j h3 h4 => half_le_sin h (by omega) h3 h4
  obtain ⟨e, he⟩ : ∃ e, e = 27 * (B * ((2 * 10 ^ 22 * N : ℕ) / n)) := ⟨_, rfl⟩
  have hslope : ∀ j, l ≤ j + 1 → j ≤ l + i → slope θ u j - e ≤ slope θ u (j + 1) := by
    intro j h3 h4
    rw [he]
    exact hu.slope_sub_le h (by omega) hB1 (by omega) (by omega) (by omega) (by omega)
      (hB _ (by omega))
  have he0 : 0 ≤ e := by rw [he]; positivity
  have b0 : -e ≤ slope θ u l := by
    have h3 := hslope k (by omega) (by omega)
    have h4 : 0 ≤ slope θ u k := by
      refine div_nonneg ?_ (le_trans (by norm_num) (hs k (by omega) (by omega)))
      rw [← hk, hl, sub_nonneg]
      exact (le_abs_self _).trans (hB k (by omega))
    rw [← hk] at h3
    linarith
  have key := (slow_descent (a := fun i => u (l + i)) (b := fun i => slope θ u (l + i))
    (s := fun i => sin ((2 * (l + i : ℕ) + 1) * θ)) (h := i) (e := e)
    (fun j hj => ?_) (fun j hj => ?_) (fun j hj => sin_le_one _) (fun j hj => ?_) he0 b0 le_rfl).1
  · refine le_trans ?_ key
    rw [add_zero, hl]
    have hi' : 10 ^ 13 * (i : ℝ) ≤ N := by exact_mod_cast hi
    have h3 : (i : ℝ) ^ 2 * 10 ^ 26 ≤ N ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hi' 2
      linarith
    have h4 : e * i ^ 2 ≤ B / 2 := by
      have e1 : e * i ^ 2 = 54 * B * N * (i ^ 2 * 10 ^ 26) / (10 ^ 4 * n) := by
        rw [he]; push_cast; field_simp; ring
      rw [e1, div_le_iff₀ (by positivity)]
      calc 54 * B * N * ((i : ℝ) ^ 2 * 10 ^ 26) ≤ 54 * B * N * (N : ℝ) ^ 2 := by gcongr
        _ = 54 * B * (N : ℝ) ^ 3 := by ring
        _ ≤ 54 * B * n := by gcongr
        _ ≤ B / 2 * (10 ^ 4 * n) := by
            have : 0 ≤ B * n := by positivity
            linarith
    linarith
  · exact add_slope u (lt_of_lt_of_le (by norm_num) (hs (l + j) (by omega) (by omega))).ne'
  · exact le_trans (by norm_num) (hs (l + j) (by omega) (by omega))
  · exact hslope (l + j) (by omega) (by omega)

end FurtherProofs.FigureEight
