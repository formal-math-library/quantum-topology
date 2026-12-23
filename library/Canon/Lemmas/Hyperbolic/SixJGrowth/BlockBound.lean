import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity

/-!
# An inequality for two coupled blocks of values of the Lobachevsky function

For `a₁, a₂, b₁, b₂` put
`B = Λ a₁ + Λ a₂ + Λ b₁ + Λ b₂ - ∑_{i, j} Λ (aᵢ + bⱼ)`.  When all four are nonnegative and all
four sums `aᵢ + bⱼ` are at most `π`, this is at most `4 Λ (s/4) - 4 Λ (s/2)`, where
`s = a₁ + a₂ + b₁ + b₂`: the value at the symmetric point.  This is a concavity statement, whose
heart is the superadditivity of the parallel sum of cotangents.  For two such blocks with
`s + s' = 2π` the sum is at most `8 Λ (π/4)`, also when a variable or a sum exceeds `π`.

This gives an elementary route to the upper bound of Belletti, Detcherry, Kalfagianni and Yang
on the exponential growth rate of quantum `6j`-symbols.
-/

namespace Hyperbolic

open Real Set

/-- The expression `Λ a₁ + Λ a₂ + Λ b₁ + Λ b₂ - ∑ Λ (aᵢ + bⱼ)` of four angles. -/
noncomputable def sixJBlock (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  lobachevsky a₁ + lobachevsky a₂ + lobachevsky b₁ + lobachevsky b₂ - lobachevsky (a₁ + b₁) -
    lobachevsky (a₁ + b₂) - lobachevsky (a₂ + b₁) - lobachevsky (a₂ + b₂)

/-- A block does not depend on the order of its first two angles. -/
theorem sixJBlock_swap_left (a₁ a₂ b₁ b₂ : ℝ) :
    sixJBlock a₂ a₁ b₁ b₂ = sixJBlock a₁ a₂ b₁ b₂ := by
  unfold sixJBlock; ring

/-- A block does not depend on the order of its last two angles. -/
theorem sixJBlock_swap_right (a₁ a₂ b₁ b₂ : ℝ) :
    sixJBlock a₁ a₂ b₂ b₁ = sixJBlock a₁ a₂ b₁ b₂ := by
  unfold sixJBlock; ring

/-- A block is symmetric in its two pairs. -/
theorem sixJBlock_swap_pairs (a₁ a₂ b₁ b₂ : ℝ) :
    sixJBlock b₁ b₂ a₁ a₂ = sixJBlock a₁ a₂ b₁ b₂ := by
  unfold sixJBlock
  rw [add_comm b₁ a₁, add_comm b₁ a₂, add_comm b₂ a₁, add_comm b₂ a₂]
  ring

/-- For angles in `[0, π]` with sum at least `π`: `-Λ x - Λ y ≤ -2 Λ ((x + y) / 2)`. -/
theorem neg_lobachevsky_add_le {x y : ℝ} (hx : x ≤ π) (hy : y ≤ π) (h : π ≤ x + y) :
    -lobachevsky x - lobachevsky y ≤ -2 * lobachevsky ((x + y) / 2) := by
  have h1 := lobachevsky_add_le_two_mul_midpoint (sub_nonneg.2 hx) (sub_nonneg.2 hy)
    (by linarith)
  rw [show (π - x + (π - y)) / 2 = π - (x + y) / 2 by ring, lobachevsky_pi_sub,
    lobachevsky_pi_sub, lobachevsky_pi_sub] at h1
  linarith

/-- For angles in `[0, π]` with sum at least `π`: `Λ x + Λ y ≤ Λ (x + y)`. -/
theorem lobachevsky_add_le_apply_add {x y : ℝ} (hx : x ≤ π) (hy : y ≤ π) (h : π ≤ x + y) :
    lobachevsky x + lobachevsky y ≤ lobachevsky (x + y) := by
  have h1 := lobachevsky_add_le (sub_nonneg.2 hx) (sub_nonneg.2 hy) (by linarith)
  rw [show π - x + (π - y) = π - (x + y - π) by ring, lobachevsky_pi_sub, lobachevsky_pi_sub,
    lobachevsky_pi_sub] at h1
  have h2 := lobachevsky_add_pi (x + y - π)
  rw [sub_add_cancel] at h2
  linarith

/-- `2 Λ (c/2) - Λ c ≤ 2 Λ (π/6)` for `c ∈ [0, π]`. -/
theorem two_mul_lobachevsky_half_sub_le {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ π) :
    2 * lobachevsky (c / 2) - lobachevsky c ≤ 2 * lobachevsky (π / 6) := by
  have h := two_mul_lobachevsky_sub_two_mul (c / 2)
  rw [show 2 * (c / 2) = c by ring] at h
  linarith [lobachevsky_le_pi_div_six (show 0 ≤ π / 2 - c / 2 by linarith)
    (show π / 2 - c / 2 ≤ π / 2 by linarith)]

/-- The cotangent of a sum. -/
theorem cot_add_eq {x y : ℝ} (hx : sin x ≠ 0) (hy : sin y ≠ 0) :
    cos (x + y) / sin (x + y) =
      (cos x / sin x * (cos y / sin y) - 1) / (cos x / sin x + cos y / sin y) := by
  have h1 : cos x / sin x * (cos y / sin y) - 1 = cos (x + y) / (sin x * sin y) := by
    rw [cos_add]; field_simp
  have h2 : cos x / sin x + cos y / sin y = sin (x + y) / (sin x * sin y) := by
    rw [sin_add]; field_simp; ring
  rw [h1, h2, div_div_div_cancel_right₀ (mul_ne_zero hx hy)]

/-- The sum of two cotangents is positive when the angles and their sum lie in `(0, π)`. -/
theorem cot_add_cot_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x + y < π) :
    0 < cos x / sin x + cos y / sin y := by
  have hsx := sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hsy := sin_pos_of_pos_of_lt_pi hy (by linarith)
  have hs := sin_pos_of_pos_of_lt_pi (add_pos hx hy) h
  rw [show cos x / sin x + cos y / sin y = sin (x + y) / (sin x * sin y) by
    rw [sin_add]; field_simp; ring]
  positivity

/-- Superadditivity of parallel sums, as used for the concavity of a block: with `A = X + Y` and
`B = P + Q` one has `(XQ - 1)/(X + Q) + (YP - 1)/(Y + P) ≤ AB/(A + B)`. -/
theorem sq_sub_mul_cot_le {X Y P Q d e : ℝ} (hA : 0 < X + Y) (hB : 0 < P + Q) (hC : 0 < X + Q)
    (hD : 0 < Y + P) :
    (d - e) ^ 2 * ((X * Q - 1) / (X + Q) + (Y * P - 1) / (Y + P)) ≤
      d ^ 2 * (X + Y) + e ^ 2 * (P + Q) := by
  have hS : 0 < (X + Y) + (P + Q) := add_pos hA hB
  have h1 : (X * Q - 1) / (X + Q) + (Y * P - 1) / (Y + P) ≤
      X * Q / (X + Q) + Y * P / (Y + P) :=
    add_le_add (div_le_div_of_nonneg_right (by linarith) hC.le)
      (div_le_div_of_nonneg_right (by linarith) hD.le)
  have h2 : X * Q / (X + Q) + Y * P / (Y + P) ≤ (X + Y) * (P + Q) / ((X + Y) + (P + Q)) := by
    rw [div_add_div _ _ hC.ne' hD.ne', div_le_div_iff₀ (mul_pos hC hD) hS]
    nlinarith [sq_nonneg (X * P - Y * Q)]
  have h3 : (d - e) ^ 2 * ((X + Y) * (P + Q) / ((X + Y) + (P + Q))) ≤
      d ^ 2 * (X + Y) + e ^ 2 * (P + Q) := by
    rw [← mul_div_assoc, div_le_iff₀ hS]
    nlinarith [sq_nonneg (d * (X + Y) + e * (P + Q))]
  exact (mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)).trans h3

/-- Where `u = a₁ + b₁` and `v = a₂ + b₂` are positive and `u + v < π`, a block is largest when
`a₁ = b₁` and `a₂ = b₂`. -/
theorem sixJBlock_le_centre_of_lt {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (hu : 0 < a₁ + b₁) (hv : 0 < a₂ + b₂) (hs : a₁ + a₂ + b₁ + b₂ < π) :
    sixJBlock a₁ a₂ b₁ b₂ ≤ 2 * lobachevsky ((a₁ + b₁) / 2) - lobachevsky (a₁ + b₁) +
      (2 * lobachevsky ((a₂ + b₂) / 2) - lobachevsky (a₂ + b₂)) -
      2 * lobachevsky ((a₁ + a₂ + b₁ + b₂) / 2) := by
  set m := (a₁ + b₁) / 2 with hm
  set n := (a₂ + b₂) / 2 with hn
  set d := (a₁ - b₁) / 2 with hd
  set e := (a₂ - b₂) / 2 with he
  -- the six angles along the segment
  set F : ℝ → ℝ := fun t => lobachevsky (m + t * d) + lobachevsky (m + t * -d) +
    lobachevsky (n + t * e) + lobachevsky (n + t * -e) - lobachevsky (m + n + t * (d - e)) -
    lobachevsky (m + n + t * -(d - e)) with hF
  have hmem : ∀ t ∈ Ioo (-1 : ℝ) 1,
      (0 < m + t * d ∧ 0 < m + t * -d) ∧ (0 < n + t * e ∧ 0 < n + t * -e) := by
    intro t ht
    have hdm : |d| ≤ m := abs_le.2 ⟨by linarith, by linarith⟩
    have hen : |e| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
    have hm0 : 0 < m := by positivity
    have hn0 : 0 < n := by positivity
    have ht' : |t| < 1 := abs_lt.2 ⟨ht.1, ht.2⟩
    have h1 : |t * d| < m := by
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg d]
    have h2 : |t * e| < n := by
      rw [abs_mul]
      nlinarith [abs_nonneg t, abs_nonneg e]
    obtain ⟨h3, h4⟩ := abs_lt.1 h1
    obtain ⟨h5, h6⟩ := abs_lt.1 h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsum : 2 * m + 2 * n < π := by rw [hm, hn]; linarith
  have key := (le_apply_zero_of_even_concave (f := F)
    (f' := fun t => -(d * log (2 * sin (m + t * d))) + -(-d * log (2 * sin (m + t * -d))) +
      -(e * log (2 * sin (n + t * e))) + -(-e * log (2 * sin (n + t * -e))) -
      -((d - e) * log (2 * sin (m + n + t * (d - e)))) -
      -(-(d - e) * log (2 * sin (m + n + t * -(d - e)))))
    (f'' := fun t => -(d * (d * (cos (m + t * d) / sin (m + t * d)))) +
      -(-d * (-d * (cos (m + t * -d) / sin (m + t * -d)))) +
      -(e * (e * (cos (n + t * e) / sin (n + t * e)))) +
      -(-e * (-e * (cos (n + t * -e) / sin (n + t * -e)))) -
      -((d - e) * ((d - e) * (cos (m + n + t * (d - e)) / sin (m + n + t * (d - e))))) -
      -(-(d - e) * (-(d - e) * (cos (m + n + t * -(d - e)) / sin (m + n + t * -(d - e))))))
    ?_ ?_ ?_ ?_ ?_).2 1 ⟨by norm_num, le_rfl⟩
  · have e1 : F 1 = lobachevsky a₁ + lobachevsky b₁ + lobachevsky a₂ + lobachevsky b₂ -
        lobachevsky (a₁ + b₂) - lobachevsky (a₂ + b₁) := by
      simp only [hF, hm, hn, hd, he]
      ring_nf
    have e0 : F 0 = 2 * lobachevsky m + 2 * lobachevsky n - 2 * lobachevsky (m + n) := by
      simp only [hF, zero_mul, add_zero]
      ring
    rw [e1, e0, show m + n = (a₁ + a₂ + b₁ + b₂) / 2 by rw [hm, hn]; ring] at key
    unfold sixJBlock
    linarith
  · refine Continuous.continuousOn ?_
    have := lobachevsky_continuous
    fun_prop
  · intro t ht
    obtain ⟨⟨p1, p2⟩, q1, q2⟩ := hmem t ht
    exact ((((((hasDerivAt_lobachevsky_line (sin_pos_of_pos_of_lt_pi p1 (by linarith)).ne').add
      (hasDerivAt_lobachevsky_line (sin_pos_of_pos_of_lt_pi p2 (by linarith)).ne')).add
      (hasDerivAt_lobachevsky_line (sin_pos_of_pos_of_lt_pi q1 (by linarith)).ne')).add
      (hasDerivAt_lobachevsky_line (sin_pos_of_pos_of_lt_pi q2 (by linarith)).ne')).sub
      (hasDerivAt_lobachevsky_line
        (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne')).sub
      (hasDerivAt_lobachevsky_line (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'))
  · intro t ht
    obtain ⟨⟨p1, p2⟩, q1, q2⟩ := hmem t ht
    exact (((((((hasDerivAt_log_two_mul_sin_line
      (sin_pos_of_pos_of_lt_pi p1 (by linarith)).ne').const_mul d).neg).add
      (((hasDerivAt_log_two_mul_sin_line
        (sin_pos_of_pos_of_lt_pi p2 (by linarith)).ne').const_mul (-d)).neg)).add
      (((hasDerivAt_log_two_mul_sin_line
        (sin_pos_of_pos_of_lt_pi q1 (by linarith)).ne').const_mul e).neg)).add
      (((hasDerivAt_log_two_mul_sin_line
        (sin_pos_of_pos_of_lt_pi q2 (by linarith)).ne').const_mul (-e)).neg)).sub
      (((hasDerivAt_log_two_mul_sin_line
        (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne').const_mul (d - e)).neg)).sub
      (((hasDerivAt_log_two_mul_sin_line
        (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne').const_mul (-(d - e))).neg)
  · intro t ht
    obtain ⟨⟨p1, p2⟩, q1, q2⟩ := hmem t ht
    have c1 := cot_add_eq (sin_pos_of_pos_of_lt_pi p1 (by linarith)).ne'
      (sin_pos_of_pos_of_lt_pi q2 (by linarith)).ne'
    have c2 := cot_add_eq (sin_pos_of_pos_of_lt_pi p2 (by linarith)).ne'
      (sin_pos_of_pos_of_lt_pi q1 (by linarith)).ne'
    rw [show m + t * d + (n + t * -e) = m + n + t * (d - e) by ring] at c1
    rw [show m + t * -d + (n + t * e) = m + n + t * -(d - e) by ring] at c2
    rw [c1, c2]
    have h := sq_sub_mul_cot_le (d := d) (e := e) (cot_add_cot_pos p1 p2 (by linarith))
      (cot_add_cot_pos q1 q2 (by linarith)) (cot_add_cot_pos p1 q2 (by linarith))
      (cot_add_cot_pos p2 q1 (by linarith))
    linear_combination h
  · intro t
    simp only [hF, neg_mul, mul_neg, neg_neg]
    ring

/-- The block is at most its value at the symmetric point with the same total. -/
theorem sixJBlock_le_symmetric {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (h₁₁ : a₁ + b₁ ≤ π) (h₁₂ : a₁ + b₂ ≤ π) (h₂₁ : a₂ + b₁ ≤ π)
    (h₂₂ : a₂ + b₂ ≤ π) :
    sixJBlock a₁ a₂ b₁ b₂ ≤ 4 * lobachevsky ((a₁ + a₂ + b₁ + b₂) / 4) -
      4 * lobachevsky ((a₁ + a₂ + b₁ + b₂) / 2) := by
  set s := a₁ + a₂ + b₁ + b₂ with hs
  have step1 : sixJBlock a₁ a₂ b₁ b₂ ≤ 2 * lobachevsky ((a₁ + b₁) / 2) - lobachevsky (a₁ + b₁) +
      (2 * lobachevsky ((a₂ + b₂) / 2) - lobachevsky (a₂ + b₂)) - 2 * lobachevsky (s / 2) := by
    rcases le_or_gt π s with h | h
    · have i1 := lobachevsky_add_le_two_mul_midpoint ha₁ hb₁ h₁₁
      have i2 := lobachevsky_add_le_two_mul_midpoint ha₂ hb₂ h₂₂
      have i3 := neg_lobachevsky_add_le h₁₂ h₂₁ (by linarith)
      rw [show (a₁ + b₂ + (a₂ + b₁)) / 2 = s / 2 by rw [hs]; ring] at i3
      unfold sixJBlock
      linarith
    · rcases eq_or_lt_of_le (add_nonneg ha₁ hb₁) with hu | hu
      · obtain rfl : a₁ = 0 := by linarith
        obtain rfl : b₁ = 0 := by linarith
        rw [hs, sixJBlock]
        simp only [zero_add, add_zero, lobachevsky_zero, zero_div, sub_zero]
        linarith
      rcases eq_or_lt_of_le (add_nonneg ha₂ hb₂) with hv | hv
      · obtain rfl : a₂ = 0 := by linarith
        obtain rfl : b₂ = 0 := by linarith
        rw [hs, sixJBlock]
        simp only [zero_add, add_zero, lobachevsky_zero, zero_div, sub_zero]
        linarith
      exact sixJBlock_le_centre_of_lt ha₁ ha₂ hb₁ hb₂ hu hv h
  have e1 := two_mul_lobachevsky_sub_two_mul ((a₁ + b₁) / 2)
  have e2 := two_mul_lobachevsky_sub_two_mul ((a₂ + b₂) / 2)
  have e3 := two_mul_lobachevsky_sub_two_mul (s / 4)
  rw [show 2 * ((a₁ + b₁) / 2) = a₁ + b₁ by ring] at e1
  rw [show 2 * ((a₂ + b₂) / 2) = a₂ + b₂ by ring] at e2
  rw [show 2 * (s / 4) = s / 2 by ring] at e3
  have step2 := lobachevsky_add_le_two_mul_midpoint
    (x := π / 2 - (a₁ + b₁) / 2) (y := π / 2 - (a₂ + b₂) / 2) (by linarith) (by linarith)
    (by linarith)
  rw [show (π / 2 - (a₁ + b₁) / 2 + (π / 2 - (a₂ + b₂) / 2)) / 2 = π / 2 - s / 4 by
    rw [hs]; ring] at step2
  linarith

/-- Symmetric values of two blocks of total `2π` add up to at most `8 Λ (π/4)`. -/
theorem symmetric_add_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2 * π) :
    4 * lobachevsky (s / 4) - 4 * lobachevsky (s / 2) +
      (4 * lobachevsky ((2 * π - s) / 4) - 4 * lobachevsky ((2 * π - s) / 2)) ≤
      8 * lobachevsky (π / 4) := by
  wlog h : s ≤ π generalizing s with H
  · have := H (s := 2 * π - s) (by linarith) (by linarith) (by linarith)
    rw [show 2 * π - (2 * π - s) = s by ring] at this
    linarith
  have h1 := two_mul_lobachevsky_sub_half_le (show 0 ≤ s / 4 by linarith)
    (show s / 4 ≤ π / 4 by linarith)
  have h2 := two_mul_lobachevsky_sub_two_mul (s / 4)
  rw [show 2 * (s / 4) = s / 2 by ring] at h1 h2
  rw [show (2 * π - s) / 4 = π / 2 - s / 4 by ring, show (2 * π - s) / 2 = π - s / 2 by ring,
    lobachevsky_pi_sub]
  linarith

/-- Symmetric values of two blocks of total `π` add up to at most `8 Λ (π/4)`. -/
theorem symmetric_add_le_of_add_eq_pi {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ π) :
    4 * lobachevsky (s / 4) - 4 * lobachevsky (s / 2) +
      (4 * lobachevsky ((π - s) / 4) - 4 * lobachevsky ((π - s) / 2)) ≤
      8 * lobachevsky (π / 4) := by
  wlog h : s ≤ π / 2 generalizing s with H
  · have := H (s := π - s) (by linarith) (by linarith) (by linarith)
    rw [show π - (π - s) = s by ring] at this
    linarith
  have hpi := pi_pos
  have h1 := two_mul_lobachevsky_sub_two_mul (s / 4)
  have h2 := two_mul_lobachevsky_sub_two_mul ((π - s) / 4)
  rw [show 2 * (s / 4) = s / 2 by ring] at h1
  rw [show 2 * ((π - s) / 4) = (π - s) / 2 by ring] at h2
  have n1 := lobachevsky_nonneg (show 0 ≤ s / 2 by linarith) (show s / 2 ≤ π / 2 by linarith)
  have n2 := lobachevsky_nonneg (show 0 ≤ (π - s) / 2 by linarith)
    (show (π - s) / 2 ≤ π / 2 by linarith)
  have m2 := lobachevsky_le_pi_div_six (show 0 ≤ π / 2 - (π - s) / 4 by linarith)
    (show π / 2 - (π - s) / 4 ≤ π / 2 by linarith)
  have m1 : lobachevsky (π / 2 - s / 4) ≤ lobachevsky (3 * π / 8) :=
    antitoneOn_lobachevsky ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have h3 := two_mul_lobachevsky_sub_two_mul (π / 8)
  rw [show 2 * (π / 8) = π / 4 by ring, show π / 2 - π / 8 = 3 * π / 8 by ring] at h3
  have m3 := lobachevsky_le_pi_div_six (show 0 ≤ π / 8 by linarith)
    (show π / 8 ≤ π / 2 by linarith)
  linarith [lobachevsky_pi_div_six_lt, lt_lobachevsky_pi_div_four]

/-- Two blocks of total `2π`, one variable of the first being at least `π`. -/
theorem sixJBlock_add_le_of_pi_le {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ} (ha₁ : π ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) (hb₄ : 0 ≤ b₄)
    (hsum : a₁ + a₂ + a₃ + a₄ + (b₁ + b₂ + b₃ + b₄) = 2 * π) :
    sixJBlock a₁ a₂ b₁ b₂ + sixJBlock a₃ a₄ b₃ b₄ ≤ 8 * lobachevsky (π / 4) := by
  obtain ⟨c, rfl⟩ : ∃ c, a₁ = c + π := ⟨a₁ - π, by ring⟩
  have e : sixJBlock (c + π) a₂ b₁ b₂ = sixJBlock c a₂ b₁ b₂ := by
    unfold sixJBlock
    rw [show c + π + b₁ = c + b₁ + π by ring, show c + π + b₂ = c + b₂ + π by ring,
      lobachevsky_add_pi, lobachevsky_add_pi, lobachevsky_add_pi]
  have k1 := sixJBlock_le_symmetric (a₁ := c) (a₂ := a₂) (b₁ := b₁) (b₂ := b₂) (by linarith) ha₂
    hb₁ hb₂ (by linarith) (by linarith) (by linarith) (by linarith)
  have k2 := sixJBlock_le_symmetric ha₃ ha₄ hb₃ hb₄ (by linarith) (by linarith) (by linarith)
    (by linarith)
  have k3 := symmetric_add_le_of_add_eq_pi (show 0 ≤ c + a₂ + b₁ + b₂ by linarith) (by linarith)
  rw [show π - (c + a₂ + b₁ + b₂) = a₃ + a₄ + b₃ + b₄ by linarith] at k3
  rw [e]
  linarith

/-- Two blocks of total `2π`, one sum of the first being at least `π`. -/
theorem sixJBlock_add_le_of_pi_le_add {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ} (ha₁' : a₁ ≤ π) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄) (hb₁ : 0 ≤ b₁) (hb₁' : b₁ ≤ π)
    (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) (hb₄ : 0 ≤ b₄) (h : π ≤ a₁ + b₁) (h₂₁ : a₂ + b₁ ≤ π)
    (hsum : a₁ + a₂ + a₃ + a₄ + (b₁ + b₂ + b₃ + b₄) = 2 * π) :
    sixJBlock a₁ a₂ b₁ b₂ + sixJBlock a₃ a₄ b₃ b₄ ≤ 8 * lobachevsky (π / 4) := by
  have hpi := pi_pos
  set x := (a₃ + a₄ + b₃ + b₄) / 4 with hx
  have k2 := sixJBlock_le_symmetric ha₃ ha₄ hb₃ hb₄ (by linarith) (by linarith) (by linarith)
    (by linarith)
  rw [show (a₃ + a₄ + b₃ + b₄) / 2 = 2 * x by rw [hx]; ring, ← hx] at k2
  have k3 := lobachevsky_add_le_apply_add ha₁' hb₁' h
  have k4 := lobachevsky_add_le_two_mul_midpoint ha₂ hb₂ (by linarith)
  have k5 := two_mul_lobachevsky_half_sub_le (add_nonneg ha₂ hb₂) (by linarith)
  have k6 := two_mul_lobachevsky_sub_two_mul x
  have k7 := lobachevsky_le_pi_div_six (show 0 ≤ π / 2 - x by linarith)
    (show π / 2 - x ≤ π / 2 by linarith)
  have k8 := lobachevsky_pi_div_six_lt
  have k9 := lt_lobachevsky_pi_div_four
  rcases le_or_gt (a₁ + b₂) π with h₁₂ | h₁₂
  · have i3 := neg_lobachevsky_add_le h₁₂ h₂₁ (by linarith)
    rw [show (a₁ + b₂ + (a₂ + b₁)) / 2 = π - 2 * x by rw [hx]; linarith, lobachevsky_pi_sub]
      at i3
    unfold sixJBlock at k2 ⊢
    linarith
  · have i3 := lobachevsky_add_le (show 0 ≤ a₁ + b₂ - π by linarith) (add_nonneg ha₂ hb₁)
      (by linarith)
    have e := lobachevsky_add_pi (a₁ + b₂ - π)
    rw [sub_add_cancel] at e
    rw [show a₁ + b₂ - π + (a₂ + b₁) = π - 2 * (2 * x) by rw [hx]; linarith,
      lobachevsky_pi_sub, ← e] at i3
    have j := two_mul_lobachevsky_sub_two_mul (2 * x)
    have n1 := lobachevsky_nonneg (show 0 ≤ π / 2 - 2 * x by linarith)
      (show π / 2 - 2 * x ≤ π / 2 by linarith)
    unfold sixJBlock at k2 ⊢
    linarith

/-- Two blocks of total `2π`, some variable or sum of the first exceeding `π`. -/
theorem sixJBlock_add_le_of_exceeds {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) (hb₄ : 0 ≤ b₄)
    (hsum : a₁ + a₂ + a₃ + a₄ + (b₁ + b₂ + b₃ + b₄) = 2 * π)
    (hbig : π < a₁ + b₁ ∨ π < a₁ + b₂ ∨ π < a₂ + b₁ ∨ π < a₂ + b₂) :
    sixJBlock a₁ a₂ b₁ b₂ + sixJBlock a₃ a₄ b₃ b₄ ≤ 8 * lobachevsky (π / 4) := by
  rcases le_or_gt π a₁ with p1 | p1
  · exact sixJBlock_add_le_of_pi_le p1 ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄ hsum
  rcases le_or_gt π a₂ with p2 | p2
  · rw [← sixJBlock_swap_left]
    exact sixJBlock_add_le_of_pi_le p2 ha₁ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄ (by linarith)
  rcases le_or_gt π b₁ with q1 | q1
  · rw [← sixJBlock_swap_pairs, ← sixJBlock_swap_pairs a₃]
    exact sixJBlock_add_le_of_pi_le q1 hb₂ hb₃ hb₄ ha₁ ha₂ ha₃ ha₄ (by linarith)
  rcases le_or_gt π b₂ with q2 | q2
  · rw [← sixJBlock_swap_pairs, ← sixJBlock_swap_pairs a₃, ← sixJBlock_swap_left]
    exact sixJBlock_add_le_of_pi_le q2 hb₁ hb₃ hb₄ ha₁ ha₂ ha₃ ha₄ (by linarith)
  -- with `π < a₁ + b₁` after renumbering, one of the two crossed sums is at most `π`
  have key : ∀ u₁ u₂ v₁ v₂ : ℝ, 0 ≤ u₁ → 0 ≤ u₂ → 0 ≤ v₁ → 0 ≤ v₂ → u₁ < π → v₁ < π →
      π < u₁ + v₁ → u₁ + u₂ + a₃ + a₄ + (v₁ + v₂ + b₃ + b₄) = 2 * π →
      sixJBlock u₁ u₂ v₁ v₂ + sixJBlock a₃ a₄ b₃ b₄ ≤ 8 * lobachevsky (π / 4) := by
    intro u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ hu hv h hs
    rcases le_or_gt (u₂ + v₁) π with h21 | h21
    · exact sixJBlock_add_le_of_pi_le_add hu.le hu₂ ha₃ ha₄ hv₁ hv.le hv₂ hb₃ hb₄ h.le h21 hs
    · rw [← sixJBlock_swap_pairs, ← sixJBlock_swap_pairs a₃]
      exact sixJBlock_add_le_of_pi_le_add hv.le hv₂ hb₃ hb₄ hu₁ hu.le hu₂ ha₃ ha₄
        (by linarith) (by linarith) (by linarith)
  rcases hbig with h | h | h | h
  · exact key a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ p1 q1 h hsum
  · rw [← sixJBlock_swap_right]
    exact key a₁ a₂ b₂ b₁ ha₁ ha₂ hb₂ hb₁ p1 q2 h (by linarith)
  · rw [← sixJBlock_swap_left]
    exact key a₂ a₁ b₁ b₂ ha₂ ha₁ hb₁ hb₂ p2 q1 h (by linarith)
  · rw [← sixJBlock_swap_left, ← sixJBlock_swap_right]
    exact key a₂ a₁ b₂ b₁ ha₂ ha₁ hb₂ hb₁ p2 q2 h (by linarith)

/-- **Two coupled blocks.** For eight nonnegative angles of total `2π`,
`B(a₁, a₂; b₁, b₂) + B(a₃, a₄; b₃, b₄) ≤ 8 Λ (π/4)`. -/
theorem sixJBlock_add_le {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃) (hb₄ : 0 ≤ b₄)
    (hsum : a₁ + a₂ + a₃ + a₄ + (b₁ + b₂ + b₃ + b₄) = 2 * π) :
    sixJBlock a₁ a₂ b₁ b₂ + sixJBlock a₃ a₄ b₃ b₄ ≤ 8 * lobachevsky (π / 4) := by
  by_cases hA : π < a₁ + b₁ ∨ π < a₁ + b₂ ∨ π < a₂ + b₁ ∨ π < a₂ + b₂
  · exact sixJBlock_add_le_of_exceeds ha₁ ha₂ ha₃ ha₄ hb₁ hb₂ hb₃ hb₄ hsum hA
  by_cases hB : π < a₃ + b₃ ∨ π < a₃ + b₄ ∨ π < a₄ + b₃ ∨ π < a₄ + b₄
  · rw [add_comm]
    exact sixJBlock_add_le_of_exceeds ha₃ ha₄ ha₁ ha₂ hb₃ hb₄ hb₁ hb₂ (by linarith) hB
  simp only [not_or, not_lt] at hA hB
  have k1 := sixJBlock_le_symmetric ha₁ ha₂ hb₁ hb₂ hA.1 hA.2.1 hA.2.2.1 hA.2.2.2
  have k2 := sixJBlock_le_symmetric ha₃ ha₄ hb₃ hb₄ hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  have k3 := symmetric_add_le (show 0 ≤ a₁ + a₂ + b₁ + b₂ by linarith) (by linarith)
  rw [show 2 * π - (a₁ + a₂ + b₁ + b₂) = a₃ + a₄ + b₃ + b₄ by linarith] at k3
  linarith

/-- **The maximum of the `6j` growth exponent.** For eight nonnegative angles of total `2π`,
`∑ᵢ Λ aᵢ + ∑ⱼ Λ bⱼ - ½ ∑ᵢⱼ Λ (aᵢ + bⱼ) ≤ 8 Λ (π/4)`. -/
theorem sum_lobachevsky_sub_half_sum_le (a b : Fin 4 → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hsum : ∑ i, a i + ∑ j, b j = 2 * π) :
    ∑ i, lobachevsky (a i) + ∑ j, lobachevsky (b j) -
      (∑ i, ∑ j, lobachevsky (a i + b j)) / 2 ≤ 8 * lobachevsky (π / 4) := by
  simp only [Fin.sum_univ_four] at hsum ⊢
  have h1 := sixJBlock_add_le (ha 0) (ha 1) (ha 2) (ha 3) (hb 0) (hb 1) (hb 2) (hb 3)
    (by linarith)
  have h2 := sixJBlock_add_le (ha 0) (ha 1) (ha 2) (ha 3) (hb 2) (hb 3) (hb 0) (hb 1)
    (by linarith)
  unfold sixJBlock at h1 h2
  linarith

end Hyperbolic
