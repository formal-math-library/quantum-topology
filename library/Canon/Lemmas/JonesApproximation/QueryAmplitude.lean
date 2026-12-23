import Canon.Lemmas.JonesApproximation.Values

/-!
# The window of the answer around the amplitude of the query word

The reduction of a quantum computation to the Jones polynomial of a plat closure on `2n` strands
asks for a number in a window around `ω d ^ (n - 1) a`, where `d = 2 cos(π/k)`, `ω` has absolute
value one and `a` is the amplitude of the query word, which is close to a point `ζ` of the chord
that the acceptance probability selects. This file gives the arithmetic that turns an answer in
the window into a number close to `ω d ^ (n - 1) ζ`.

* `JonesApproximation.norm_sub_le_of_norm_sub_lt_window`: a number in the window of radius
  `(1 / c₀) d ^ (3n) / N` around `ω d ^ (n - 1) a` is within `d ^ (n - 1) / (40 k)` of
  `ω d ^ (n - 1) ζ` when `d / (c₀ sin(π/k))` plus the distance from `a` to `ζ` is at most
  `1 / (40 k)`.
* `JonesApproximation.exists_window_constant`: a constant `c₀` with
  `d / (c₀ sin(π/k)) ≤ 1 / (80 k)`.
* `JonesApproximation.norm_sub_le_of_norm_sub_lt_window_of_le`: the case of an amplitude within
  `(2 T + 1) / m` of `ζ` with `m ≥ 80 k (2 T + 1)`.
-/

namespace JonesApproximation

open JonesRep Matrix

/-- The window of the answer. Let `k ≥ 3`, `d = 2 cos(π/k)`, `n ≥ 1`, and let `ω` have absolute
value one. If `a` is within `η` of `ζ`, the number `u` lies in the window of radius
`(1 / c₀) d ^ (3n) / N` around `ω d ^ (n - 1) a`, with `N` the renormalisation of the path model
on `2n` strands, and `d / (c₀ sin(π/k)) + η ≤ 1 / (40 k)`, then `u` is within
`d ^ (n - 1) / (40 k)` of `ω d ^ (n - 1) ζ`. -/
theorem norm_sub_le_of_norm_sub_lt_window {k : ℕ} (hk : 3 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {c₀ η : ℝ} {ω a ζ u : ℂ} (hω : ‖ω‖ = 1) (ha : ‖a - ζ‖ ≤ η)
    (hc : 2 * Real.cos (Real.pi / k) / (c₀ * Real.sin (Real.pi / k)) + η ≤ 1 / (40 * k))
    (hu : ‖u - ω * ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ (n - 1) * a‖ <
      1 / c₀ * (2 * Real.cos (Real.pi / k)) ^ (3 * n) / normFactor k (2 * n)) :
    ‖u - ω * (((2 * Real.cos (Real.pi / k)) ^ (n - 1) : ℝ) : ℂ) * ζ‖ ≤
      (2 * Real.cos (Real.pi / k)) ^ (n - 1) / (40 * k) := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 * Real.cos (Real.pi / k) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sin (Real.pi / k) := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ two_mul_cos_pos hk
  have hwin : 1 / c₀ * (2 * Real.cos (Real.pi / k)) ^ (3 * n) / normFactor k (2 * n) =
      d ^ (n - 1) * (d / (c₀ * s)) := by
    rw [mul_div_assoc, two_mul_cos_pow_div_normFactor hk n, ← hd, ← hs]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  rw [hwin] at hu
  rw [← hd] at hu hc ⊢
  rw [← hs] at hc
  have hpow : 0 < d ^ (n - 1) := pow_pos hd0 _
  have h1 : u - ω * ((d ^ (n - 1) : ℝ) : ℂ) * ζ =
      (u - ω * (d : ℂ) ^ (n - 1) * a) + ω * ((d ^ (n - 1) : ℝ) : ℂ) * (a - ζ) := by
    push_cast
    ring
  have h2 : ‖ω * ((d ^ (n - 1) : ℝ) : ℂ) * (a - ζ)‖ ≤ d ^ (n - 1) * η := by
    rw [norm_mul, norm_mul, hω, one_mul, Complex.norm_real, Real.norm_of_nonneg hpow.le]
    exact mul_le_mul_of_nonneg_left ha hpow.le
  calc ‖u - ω * ((d ^ (n - 1) : ℝ) : ℂ) * ζ‖
      ≤ ‖u - ω * (d : ℂ) ^ (n - 1) * a‖ + ‖ω * ((d ^ (n - 1) : ℝ) : ℂ) * (a - ζ)‖ := by
        rw [h1]
        exact norm_add_le _ _
    _ ≤ d ^ (n - 1) * (d / (c₀ * s)) + d ^ (n - 1) * η := add_le_add hu.le h2
    _ = d ^ (n - 1) * (d / (c₀ * s) + η) := by ring
    _ ≤ d ^ (n - 1) * (1 / (40 * k)) := mul_le_mul_of_nonneg_left hc hpow.le
    _ = d ^ (n - 1) / (40 * k) := by ring

/-- For `k ≥ 3` some positive natural number `c₀` makes the relative radius
`d / (c₀ sin(π/k))` of the window at most `1 / (80 k)`, where `d = 2 cos(π/k)`. -/
theorem exists_window_constant {k : ℕ} (hk : 3 ≤ k) :
    ∃ c₀ : ℕ, 0 < c₀ ∧
      2 * Real.cos (Real.pi / k) / (c₀ * Real.sin (Real.pi / k)) ≤ 1 / (80 * k) := by
  have hd0 := two_mul_cos_pos hk
  have hs0 := sin_pi_div_pos hk
  have hk0 : (0 : ℝ) < k := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain ⟨c, hc⟩ := exists_nat_gt (80 * k * (2 * Real.cos (Real.pi / k)) /
    Real.sin (Real.pi / k))
  have hc0 : (0 : ℝ) < c := lt_of_le_of_lt (by positivity) hc
  refine ⟨c, by exact_mod_cast hc0, ?_⟩
  rw [div_lt_iff₀ hs0] at hc
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The window of the answer for an amplitude known to precision `(2 T + 1) / m`. Let `k ≥ 3`,
`d = 2 cos(π/k)`, `n ≥ 1`, let `ω` have absolute value one, let the constant `c₀` satisfy
`d / (c₀ sin(π/k)) ≤ 1 / (80 k)`, and let `a` be within `(2 T + 1) / m` of `ζ`, where
`m ≥ 80 k (2 T + 1)`. Then every number `u` in the window of radius `(1 / c₀) d ^ (3n) / N`
around `ω d ^ (n - 1) a` is within `d ^ (n - 1) / (40 k)` of `ω d ^ (n - 1) ζ`. -/
theorem norm_sub_le_of_norm_sub_lt_window_of_le {k : ℕ} (hk : 3 ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {c₀ : ℝ} (hc : 2 * Real.cos (Real.pi / k) / (c₀ * Real.sin (Real.pi / k)) ≤ 1 / (80 * k))
    {T m : ℕ} (hm : 80 * k * (2 * T + 1) ≤ m) {ω a ζ u : ℂ} (hω : ‖ω‖ = 1)
    (ha : ‖a - ζ‖ ≤ (2 * T + 1) * (1 / (m : ℝ)))
    (hu : ‖u - ω * ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ (n - 1) * a‖ <
      1 / c₀ * (2 * Real.cos (Real.pi / k)) ^ (3 * n) / normFactor k (2 * n)) :
    ‖u - ω * (((2 * Real.cos (Real.pi / k)) ^ (n - 1) : ℝ) : ℂ) * ζ‖ ≤
      (2 * Real.cos (Real.pi / k)) ^ (n - 1) / (40 * k) := by
  have hk0 : (0 : ℝ) < k := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hm' : (80 : ℝ) * k * (2 * T + 1) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm'
  have h2 : (2 * (T : ℝ) + 1) * (1 / m) ≤ 1 / (80 * k) := by
    rw [mul_one_div, div_le_div_iff₀ hm0 (by positivity)]
    linarith
  have h3 : 2 * Real.cos (Real.pi / k) / (c₀ * Real.sin (Real.pi / k)) +
      (2 * (T : ℝ) + 1) * (1 / m) ≤ 1 / (40 * k) := by
    have e : (1 : ℝ) / (40 * k) = 1 / (80 * k) + 1 / (80 * k) := by
      field_simp
      norm_num
    rw [e]
    exact add_le_add hc h2
  exact norm_sub_le_of_norm_sub_lt_window hk hn hω ha h3 hu

end JonesApproximation
