import Canon.Lemmas.FurtherProofs.FigureEightGrowth.NearSolution

/-!
# Decay after the turning point

After the turning point the near solutions of the recursion of the figure-eight knot oscillate.
Their amplitude does not increase, by Sonin's inequality, and near the turning point it decays like
a power of the distance: the energy oscillates between its two terms, of which only one grows.

## Main definitions

* `FurtherProofs.FigureEight.correctedEnergy`: a function that grows like the power `3/4` of the
  distance.

## Main results

* `FurtherProofs.FigureEight.IsNearSolution.amplitude_le`: the amplitude does not increase.
* `FurtherProofs.FigureEight.IsNearSolution.right_decay`: the decay.
-/

open Real

namespace FurtherProofs.FigureEight

/-- The amplitude does not increase after the turning point, up to a small error. -/
theorem IsNearSolution.amplitude_le {θ : ℝ} {u : ℕ → ℝ} {n l₀ l : ℕ} (hu : IsNearSolution θ u)
    (h : 6 * n * θ = π) (hn : 10 ≤ n) (h1 : 2 * n + 1 ≤ l₀) (hl : l₀ ≤ l) (h2 : l + 1 ≤ 3 * n) :
    amplitude θ u l ≤ amplitude θ u l₀ + 24 * θ ^ 3 * (l - l₀) := by
  have hθ := mesh_pos (by omega) h
  induction l, hl using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    obtain ⟨h3, h4⟩ := stiffness_increase h hn (show 2 * n ≤ l by omega) (by omega)
    have h5 := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 24) hθ) h3
    have h6 := hu.sonin (sin_phase_pos h (by omega) (by omega : l + 1 ≤ 3 * n)).ne'
      (sin_phase_pos h (by omega) h2).ne' (stiffness_pos h hn (by omega) (by omega)) (by linarith)
    refine h6.trans ?_
    have h7 : (24 * θ ^ 2 * |cos ((l + 1 : ℕ) * θ)|) ^ 2 /
          (stiffness θ ((2 * (l + 1 : ℕ) + 1) * θ) - stiffness θ ((2 * l + 1) * θ)) ≤
        24 * θ ^ 3 := by
      rw [div_le_iff₀ (by linarith), abs_of_pos h3]
      have h8 := cos_le_one ((l + 1 : ℕ) * θ)
      calc (24 * θ ^ 2 * cos ((l + 1 : ℕ) * θ)) ^ 2
          = 24 * θ ^ 3 * (24 * θ * cos ((l + 1 : ℕ) * θ)) * cos ((l + 1 : ℕ) * θ) := by ring
        _ ≤ 24 * θ ^ 3 * (24 * θ * cos ((l + 1 : ℕ) * θ)) * 1 := by gcongr
        _ ≤ _ := by rw [mul_one]; gcongr
    have h9 := ih (by omega)
    have h10 : 24 * θ ^ 3 * (((l + 1 : ℕ) : ℝ) - l₀) = 24 * θ ^ 3 * (l - l₀) + 24 * θ ^ 3 := by
      push_cast; ring
    linarith

/-- Two neighbouring values are bounded by the amplitude. -/
theorem sq_le_amplitude {θ : ℝ} {n l : ℕ} (u : ℕ → ℝ) (h : 6 * n * θ = π) (hn : 10 ≤ n)
    (h1 : 2 * n + 1 ≤ l) (h2 : l + 1 ≤ 3 * n) :
    u l ^ 2 ≤ amplitude θ u l ∧ u (l + 1) ^ 2 ≤ amplitude θ u l := by
  have hD := stiffness_pos h hn h1 h2
  constructor
  · rw [amplitude, le_div_iff₀ hD, energy]
    nlinarith [sq_nonneg (velocity θ u l)]
  · rw [amplitude, le_div_iff₀ hD, energy_eq u (sin_phase_pos h (by omega) h2).ne']
    nlinarith [sq_nonneg ((turn θ ((2 * l + 1) * θ) * u (l + 1) - u l) / sin ((2 * l + 1) * θ))]

/-- The energy at the distance `m` after the turning point, corrected by the product of the two
coordinates. -/
noncomputable def correctedEnergy (θ : ℝ) (u : ℕ → ℝ) (n m : ℕ) : ℝ :=
  energy θ u (2 * n + m) + 13 / 20 * (1 / m) * (u (2 * n + m) * velocity θ u (2 * n + m))

/-- The corrected energy grows more slowly than the stiffness. -/
theorem IsNearSolution.correctedEnergy_succ_le {θ : ℝ} {u : ℕ → ℝ} {n m : ℕ} {κ : ℝ}
    (hu : IsNearSolution θ u) (h : 6 * n * θ = π) (hn : 10 ≤ n) (h50 : 50 ≤ m)
    (hm : 1000 * (m + 1) ≤ n) (hm3 : 32 * n ≤ m ^ 3) (hκ : 1 ≤ κ * n ^ 2) :
    correctedEnergy θ u n (m + 1) + κ ≤
      (1 + 3 / 4 * (1 / m)) * (correctedEnergy θ u n m + κ) := by
  have hθ := mesh_pos (by omega) h
  have hθn := mesh_lt h
  have hn6 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : 1000 * ((m : ℝ) + 1) ≤ n := by exact_mod_cast hm
  have hm0 : (50 : ℝ) ≤ m := by exact_mod_cast h50
  obtain ⟨d1, d2, d3⟩ := stiffness_near_turning h hn hm hm3
  obtain ⟨p1, p2, p3⟩ := turn_near h hn hm
  have h0 : sin ((2 * (2 * n + m : ℕ) + 1) * θ) ≠ 0 :=
    (sin_phase_pos h (by omega) (by omega)).ne'
  obtain ⟨η, e1, e2⟩ := hu (2 * n + m) h0 (sin_phase_pos h (by omega) (by omega)).ne'
  have e3 : velocity θ u (2 * n + m + 1) = (turn θ ((2 * (2 * n + m : ℕ) + 1) * θ) *
      u (2 * n + m + 1) - u (2 * n + m)) / sin ((2 * (2 * n + m : ℕ) + 1) * θ) + η := e2
  have e4 : |η| ≤ 24 * θ ^ 2 :=
    e1.trans (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _))
  have e5 : 100 * η ^ 2 ≤ κ * (1 / (m : ℝ)) ^ 2 := by
    have a1 : θ * m ≤ 1 / 1000 := by nlinarith
    have a2 : (θ * m) ^ 2 * (θ * n) ^ 2 ≤ (1 / 1000) ^ 2 * (53 / 100) ^ 2 := by gcongr
    have a3 : 57600 * θ ^ 4 * m ^ 2 * (n : ℝ) ^ 2 ≤ κ * n ^ 2 := by
      have : 57600 * θ ^ 4 * m ^ 2 * (n : ℝ) ^ 2 = 57600 * ((θ * m) ^ 2 * (θ * n) ^ 2) := by ring
      rw [this]
      norm_num at a2
      linarith
    have a4 := le_of_mul_le_mul_right a3 (by positivity)
    have a5 : η ^ 2 ≤ (24 * θ ^ 2) ^ 2 := by
      rw [← sq_abs η]
      exact pow_le_pow_left₀ (abs_nonneg _) e4 2
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc 100 * η ^ 2 * (m : ℝ) ^ 2 ≤ 100 * (24 * θ ^ 2) ^ 2 * (m : ℝ) ^ 2 := by gcongr
      _ = 57600 * θ ^ 4 * m ^ 2 := by ring
      _ ≤ κ := a4
  have e6 := product_transfer (p := u (2 * n + m)) (q := u (2 * n + m + 1)) h0 (turn_sq_add θ _)
  have i1 : 1 / ((m : ℝ) + 1) ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by linarith)
  have i2 : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) ≤ (1 / (m : ℝ)) ^ 2 := by
    have e : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / m * (1 / ((m : ℝ) + 1)) := by
      field_simp; ring
    rw [e, sq]
    gcongr
  have key := lyapunov_step (q := u (2 * n + m + 1))
    (v := (turn θ ((2 * (2 * n + m : ℕ) + 1) * θ) *
      u (2 * n + m + 1) - u (2 * n + m)) / sin ((2 * (2 * n + m : ℕ) + 1) * θ))
    (by positivity) (one_div_le_one_div_of_le (by norm_num) hm0)
    (by positivity) i1 i2 d1 d2 p1 p2 (sq_nonneg _) p3 d3 e5
  rw [correctedEnergy, correctedEnergy, energy_eq u h0, ← add_assoc (2 * n) m 1, energy, e3]
  have e7 : velocity θ u (2 * n + m) = (u (2 * n + m + 1) -
    turn θ ((2 * (2 * n + m : ℕ) + 1) * θ) * u (2 * n + m)) /
      sin ((2 * (2 * n + m : ℕ) + 1) * θ) := rfl
  rw [e7, e6]
  push_cast at key ⊢
  linarith

/-- The energy after the turning point is nonnegative. -/
theorem energy_nonneg {θ : ℝ} {n m : ℕ} (u : ℕ → ℝ) (h : 6 * n * θ = π) (hn : 10 ≤ n)
    (hm : 1000 * (m + 1) ≤ n) (hm3 : 32 * n ≤ m ^ 3) : 0 ≤ energy θ u (2 * n + m) := by
  have d1 := (stiffness_near_turning h hn hm hm3).1
  rw [energy]
  have : 0 ≤ stiffness θ ((2 * (2 * n + m : ℕ) + 1) * θ) := le_trans (by positivity) d1
  positivity

/-- The correction is at most half of the energy. -/
theorem abs_correctedEnergy_sub_le {θ : ℝ} {n m : ℕ} (u : ℕ → ℝ) (h : 6 * n * θ = π) (hn : 10 ≤ n)
    (hm : 1000 * (m + 1) ≤ n) (hm3 : 32 * n ≤ m ^ 3) :
    |correctedEnergy θ u n m - energy θ u (2 * n + m)| ≤ energy θ u (2 * n + m) / 2 := by
  have d1 := (stiffness_near_turning h hn hm hm3).1
  rw [correctedEnergy, add_sub_cancel_left, energy]
  generalize stiffness θ ((2 * (2 * n + m : ℕ) + 1) * θ) = D at *
  generalize velocity θ u (2 * n + m) = v
  generalize u (2 * n + m) = x
  generalize 1 / (m : ℝ) = i at *
  have h1 := mul_nonneg (sub_nonneg.2 d1) (sq_nonneg x)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (v + 13 / 20 * i * x), sq_nonneg (v - 13 / 20 * i * x),
    sq_nonneg (i * x)]

/-- The growth factors of the corrected energy multiply to a power of the distance. -/
theorem one_add_pow_mul_le {m : ℝ} (hm : 50 ≤ m) :
    (1 + 3 / 4 * (1 / m)) ^ 4 * (m - 1) ^ 3 ≤ m ^ 3 := by
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / m := ⟨_, rfl⟩
  have i0 : 0 ≤ i := by rw [hi]; positivity
  have i1 : i ≤ 1 / 50 := by rw [hi]; exact one_div_le_one_div_of_le (by norm_num) hm
  have e : (m - 1) ^ 3 = m ^ 3 * (1 - i) ^ 3 := by
    rw [hi, ← mul_pow, mul_sub, mul_one, mul_one_div_cancel (by linarith)]
  have h1 : (1 + 3 / 4 * i) ^ 4 * (1 - i) ^ 3 ≤ 1 := by
    have h2 : 0 ≤ i ^ 2 * (21 / 8 - 609 / 256 * i ^ 2 - 189 / 256 * i ^ 3) := by
      have h3 : i ^ 2 ≤ (1 / 50) ^ 2 := pow_le_pow_left₀ i0 i1 2
      have h4 : i ^ 3 ≤ (1 / 50) ^ 3 := pow_le_pow_left₀ i0 i1 3
      refine mul_nonneg (sq_nonneg i) ?_
      norm_num at h3 h4
      linarith
    have h5 : 0 ≤ i ^ 2 * (7 / 16 * i + 189 / 256 * i ^ 4 + 81 / 256 * i ^ 5) := by positivity
    have h6 : (1 + 3 / 4 * i) ^ 4 * (1 - i) ^ 3 =
        1 - i ^ 2 * (21 / 8 - 609 / 256 * i ^ 2 - 189 / 256 * i ^ 3) -
          i ^ 2 * (7 / 16 * i + 189 / 256 * i ^ 4 + 81 / 256 * i ^ 5) := by ring
    linarith
  rw [← hi, e]
  calc (1 + 3 / 4 * i) ^ 4 * (m ^ 3 * (1 - i) ^ 3)
      = m ^ 3 * ((1 + 3 / 4 * i) ^ 4 * (1 - i) ^ 3) := by ring
    _ ≤ m ^ 3 * 1 := by gcongr
    _ = m ^ 3 := mul_one _

/-- The corrected energy grows at most like the power `3/4` of the distance from the turning
point. -/
theorem IsNearSolution.correctedEnergy_pow_le {θ : ℝ} {u : ℕ → ℝ} {n m₀ m : ℕ} {κ : ℝ}
    (hu : IsNearSolution θ u) (h : 6 * n * θ = π) (hn : 10 ≤ n) (h50 : 50 ≤ m₀) (hm₀ : m₀ ≤ m)
    (hm : 1000 * (m + 1) ≤ n) (hm3 : 32 * n ≤ m₀ ^ 3) (hκ : 1 ≤ κ * n ^ 2) (hκ0 : 0 ≤ κ) :
    (correctedEnergy θ u n m + κ) ^ 4 * ((m₀ : ℝ) - 1) ^ 3 ≤
      (correctedEnergy θ u n m₀ + κ) ^ 4 * ((m : ℝ) - 1) ^ 3 := by
  have h1 : (50 : ℝ) ≤ m₀ := by exact_mod_cast h50
  induction m, hm₀ using Nat.le_induction with
  | base => exact le_rfl
  | succ m hl ih =>
    have h2 : (50 : ℝ) ≤ m := by exact_mod_cast h50.trans hl
    have h3 := hu.correctedEnergy_succ_le h hn (h50.trans hl) (by omega)
      (hm3.trans (Nat.pow_le_pow_left hl 3)) hκ
    have h4 : 0 ≤ correctedEnergy θ u n (m + 1) + κ := by
      have h5 := abs_correctedEnergy_sub_le u h hn hm
        (hm3.trans (Nat.pow_le_pow_left (by omega) 3))
      have h6 := energy_nonneg u h hn hm (hm3.trans (Nat.pow_le_pow_left (by omega) 3))
      linarith [(abs_le.1 h5).1]
    have h7 : (0 : ℝ) ≤ (m₀ - 1) ^ 3 := pow_nonneg (by linarith) 3
    calc (correctedEnergy θ u n (m + 1) + κ) ^ 4 * ((m₀ : ℝ) - 1) ^ 3
        ≤ ((1 + 3 / 4 * (1 / m)) * (correctedEnergy θ u n m + κ)) ^ 4 * ((m₀ : ℝ) - 1) ^ 3 := by
          gcongr
      _ = (1 + 3 / 4 * (1 / m)) ^ 4 *
            ((correctedEnergy θ u n m + κ) ^ 4 * ((m₀ : ℝ) - 1) ^ 3) := by ring
      _ ≤ (1 + 3 / 4 * (1 / m)) ^ 4 *
            ((correctedEnergy θ u n m₀ + κ) ^ 4 * ((m : ℝ) - 1) ^ 3) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
      _ = (correctedEnergy θ u n m₀ + κ) ^ 4 *
            ((1 + 3 / 4 * (1 / m)) ^ 4 * ((m : ℝ) - 1) ^ 3) := by ring
      _ ≤ (correctedEnergy θ u n m₀ + κ) ^ 4 * (m : ℝ) ^ 3 := by
          gcongr
          exact one_add_pow_mul_le h2
      _ = _ := by push_cast; ring

/-- The slope of a bounded near solution near the turning point. -/
theorem IsNearSolution.slope_start_le {θ : ℝ} {u : ℕ → ℝ} {n N : ℕ} {B : ℝ}
    (hu : IsNearSolution θ u) (h : 6 * n * θ = π) (hN : 8 ≤ N) (hNn : N ^ 3 ≤ n) (hB1 : 1 ≤ B)
    (hB : ∀ j ≤ 3 * n, |u j| ≤ B) : slope θ u (2 * n + 4 * N) * N ≤ 193 * B := by
  have hn64 : 64 * N ≤ n := by
    refine le_trans ?_ hNn
    have := Nat.mul_le_mul (Nat.mul_le_mul hN hN) (le_refl N)
    calc 64 * N = 8 * 8 * N := by ring
      _ ≤ N * N * N := this
      _ = N ^ 3 := by ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hNn' : (N : ℝ) ^ 3 ≤ n := by exact_mod_cast hNn
  have key := slope_le (a := fun i => u (2 * n + 4 * N + i))
    (b := fun i => slope θ u (2 * n + 4 * N + i))
    (s := fun i => sin ((2 * (2 * n + 4 * N + i : ℕ) + 1) * θ)) (h := N)
    (e := 27 * (B * ((7 * N : ℕ) / n))) (B := 2 * B) ?_ ?_ ?_ (by positivity) ?_ (by linarith)
  · have e1 : 27 * (B * ((7 * N : ℕ) / (n : ℝ))) * (N : ℝ) ^ 2 = 189 * B * ((N : ℝ) ^ 3 / n) := by
      push_cast; ring
    have e2 : (N : ℝ) ^ 3 / n ≤ 1 := (div_le_one hn0).2 hNn'
    have e3 : 189 * B * ((N : ℝ) ^ 3 / n) ≤ 189 * B * 1 := by gcongr
    simp only [add_zero] at key
    linarith
  · intro i hi
    exact add_slope u (lt_of_lt_of_le (by norm_num)
      (half_le_sin h (by omega) (by omega : n ≤ 2 * (2 * n + 4 * N + i)) (by omega))).ne'
  · intro i hi
    exact half_le_sin h (by omega) (by omega : n ≤ 2 * (2 * n + 4 * N + i)) (by omega)
  · intro i hi
    exact hu.slope_sub_le h (by omega) hB1 (by omega) (by omega) (by omega) (by omega)
      (hB _ (by omega))
  · have h1 := (abs_le.1 (hB (2 * n + 4 * N + N) (by omega))).2
    have h2 := (abs_le.1 (hB (2 * n + 4 * N + 0) (by omega))).1
    linarith

/-- The energy of a bounded near solution near the turning point. -/
theorem IsNearSolution.energy_start_le {θ : ℝ} {u : ℕ → ℝ} {n N : ℕ} {B : ℝ}
    (hu : IsNearSolution θ u) (h : 6 * n * θ = π) (hN : 64 ≤ N) (hNn : N ^ 3 ≤ n)
    (hnN : n ≤ 2 * N ^ 3) (hB1 : 1 ≤ B) (hB : ∀ j ≤ 3 * n, |u j| ≤ B) :
    energy θ u (2 * n + 4 * N) * n ≤ 81000 * B ^ 2 * N := by
  have hn64 : 4096 * N ≤ n := by
    refine le_trans ?_ hNn
    have := Nat.mul_le_mul (Nat.mul_le_mul hN hN) (le_refl N)
    calc 4096 * N = 64 * 64 * N := by ring
      _ ≤ N * N * N := this
      _ = N ^ 3 := by ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have hNn' : (N : ℝ) ^ 3 ≤ n := by exact_mod_cast hNn
  have hnN' : (n : ℝ) ≤ 2 * (N : ℝ) ^ 3 := by exact_mod_cast hnN
  have s1 := hu.slope_start_le h (by omega) hNn hB1 hB
  have s2 := hu.neg.slope_start_le h (by omega) hNn hB1 (fun j hj => by
    rw [Pi.neg_apply, abs_neg]; exact hB j hj)
  rw [slope_neg, neg_mul] at s2
  have hx := hB (2 * n + 4 * N) (by omega)
  have b1 : |bend θ (2 * n + 4 * N)| ≤ 10 * ((5 * N : ℕ) / n) := by
    refine abs_bend_le h (by omega) (by omega) (by omega) ?_
    have : ((2 * n + 4 * N : ℕ) : ℝ) - 2 * n = 4 * N := by push_cast; ring
    rw [this, abs_of_nonneg (by positivity)]
    push_cast
    linarith
  have hv : |velocity θ u (2 * n + 4 * N) * N| ≤ 200 * B := by
    have e1 : |bend θ (2 * n + 4 * N) * u (2 * n + 4 * N) * N| ≤ 7 * B := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N)]
      calc _ ≤ 10 * ((5 * N : ℕ) / (n : ℝ)) * B * N := by gcongr
        _ = 50 * (N : ℝ) ^ 2 / n * B := by push_cast; ring
        _ ≤ 7 * B := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            rw [div_le_iff₀ hn0]
            nlinarith [sq_nonneg (N : ℝ)]
    rw [velocity_eq, sub_mul]
    refine (abs_sub _ _).trans ?_
    have e2 : |slope θ u (2 * n + 4 * N) * N| ≤ 193 * B := abs_le.2 ⟨by linarith, s1⟩
    linarith
  have hv2 : (velocity θ u (2 * n + 4 * N) * N) ^ 2 ≤ (200 * B) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hv3 : velocity θ u (2 * n + 4 * N) ^ 2 * n ≤ 80000 * B ^ 2 * N := by
    have e1 : velocity θ u (2 * n + 4 * N) ^ 2 * n ≤
        velocity θ u (2 * n + 4 * N) ^ 2 * (2 * (N : ℝ) ^ 3) := by gcongr
    have e2 : velocity θ u (2 * n + 4 * N) ^ 2 * (2 * (N : ℝ) ^ 3) =
        2 * (velocity θ u (2 * n + 4 * N) * N) ^ 2 * N := by ring
    have e3 : 2 * (velocity θ u (2 * n + 4 * N) * N) ^ 2 * N ≤ 2 * (200 * B) ^ 2 * N := by gcongr
    linarith
  have hD := (stiffness_near (m := 4 * N) h (by omega) (by omega)).2
  have ht := (tan_bounds h (by omega)).2
  have hD2 : stiffness θ ((2 * (2 * n + 4 * N : ℕ) + 1) * θ) * n ≤ 40 * N := by
    have e1 : 8 * (sin θ / cos θ) * n ≤ 43 / 10 := by rwa [le_div_iff₀ hn0] at ht
    have e2 : 1745 / 1000 * (8 * (sin θ / cos θ)) * ((4 * N : ℕ) + 1) * n =
        1745 / 1000 * (8 * (sin θ / cos θ) * n) * ((4 * N : ℕ) + 1) := by ring
    have e3 : 1745 / 1000 * (8 * (sin θ / cos θ) * n) * ((4 * N : ℕ) + 1) ≤
        1745 / 1000 * (43 / 10) * ((4 * N : ℕ) + 1) := by gcongr
    have e4 := mul_le_mul_of_nonneg_right hD hn0.le
    push_cast at *
    linarith
  have hu2 : u (2 * n + 4 * N) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [energy, add_mul]
  have e5 : stiffness θ ((2 * (2 * n + 4 * N : ℕ) + 1) * θ) * u (2 * n + 4 * N) ^ 2 * n =
      stiffness θ ((2 * (2 * n + 4 * N : ℕ) + 1) * θ) * n * u (2 * n + 4 * N) ^ 2 := by ring
  have e6 : stiffness θ ((2 * (2 * n + 4 * N : ℕ) + 1) * θ) * n * u (2 * n + 4 * N) ^ 2 ≤
      40 * N * B ^ 2 := by gcongr
  rw [e5]
  nlinarith [mul_nonneg (sq_nonneg B) (by linarith : (0 : ℝ) ≤ N)]

/-- The amplitude of a bounded near solution decays like the power `1/8` of the distance after the
turning point. -/
theorem IsNearSolution.amplitude_near_le {θ : ℝ} {u : ℕ → ℝ} {n N m : ℕ} {B : ℝ}
    (hu : IsNearSolution θ u) (h : 6 * n * θ = π) (hN : 64 ≤ N) (hNn : N ^ 3 ≤ n)
    (hnN : n ≤ 2 * N ^ 3) (hB1 : 1 ≤ B) (hB : ∀ j ≤ 3 * n, |u j| ≤ B) (hm : 4 * N ≤ m)
    (hmn : 1000 * (m + 1) ≤ n) :
    amplitude θ u (2 * n + m) ^ 8 * m ^ 2 ≤ 10 ^ 34 * B ^ 16 * N ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn3 : 32 * n ≤ (4 * N) ^ 3 := by
    calc 32 * n ≤ 32 * (2 * N ^ 3) := by omega
      _ = (4 * N) ^ 3 := by ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = B ^ 2 * N / n := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκ1 : 1 ≤ κ * n ^ 2 := by
    have e : κ * n ^ 2 = B ^ 2 * N * n := by rw [hκ]; field_simp
    rw [e]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB1) (by linarith)) hn1
  have key := hu.correctedEnergy_pow_le h (by omega) (by omega) hm hmn hn3 hκ1 hκ0
  have hm3 : 32 * n ≤ m ^ 3 := hn3.trans (Nat.pow_le_pow_left hm 3)
  have c1 := (abs_le.1 (abs_correctedEnergy_sub_le u h (by omega) hmn hm3)).1
  have c2 := (abs_le.1 (abs_correctedEnergy_sub_le (m := 4 * N) u h (by omega) (by omega) hn3)).2
  have c3 := energy_nonneg u h (by omega) hmn hm3
  have c4 := energy_nonneg (m := 4 * N) u h (by omega) (by omega) hn3
  have c5 := (abs_le.1 (abs_correctedEnergy_sub_le (m := 4 * N) u h (by omega) (by omega) hn3)).1
  have hE := hu.energy_start_le h hN hNn hnN hB1 hB
  have hE' : energy θ u (2 * n + 4 * N) ≤ 81000 * κ := by
    rw [hκ, mul_div_assoc', le_div_iff₀ hn0]
    linarith
  have hΦ : correctedEnergy θ u n (4 * N) + κ ≤ 122000 * κ := by linarith
  -- the stiffness from below
  have hD : 7 * (m / n) ≤ stiffness θ ((2 * (2 * n + m : ℕ) + 1) * θ) := by
    refine le_trans ?_ (stiffness_near h (by omega) (by omega)).1
    have ht := (tan_bounds h (by omega)).1
    calc (7 : ℝ) * (m / n) ≤ 172 / 100 * (416 / 100 / n) * m := by
          have : 172 / 100 * (416 / 100 / (n : ℝ)) * m = 172 / 100 * (416 / 100) * (m / n) := by
            ring
          rw [this]
          gcongr
          norm_num
      _ ≤ _ := by gcongr
  have hD0 : 0 < stiffness θ ((2 * (2 * n + m : ℕ) + 1) * θ) := lt_of_lt_of_le (by positivity) hD
  have hA0 : 0 ≤ amplitude θ u (2 * n + m) := div_nonneg c3 hD0.le
  have hA : 7 / 2 * (m / n) * amplitude θ u (2 * n + m) ≤ correctedEnergy θ u n m + κ := by
    have e1 : amplitude θ u (2 * n + m) * stiffness θ ((2 * (2 * n + m : ℕ) + 1) * θ) =
        energy θ u (2 * n + m) := div_mul_cancel₀ _ hD0.ne'
    have e2 := mul_le_mul_of_nonneg_left hD hA0
    linarith
  generalize amplitude θ u (2 * n + m) = A at *
  generalize correctedEnergy θ u n m + κ = X at *
  have hX₀ : 0 ≤ correctedEnergy θ u n (4 * N) + κ := by linarith
  generalize correctedEnergy θ u n (4 * N) + κ = X₀ at *
  have k1 : (7 / 2 * (m / n) * A) ^ 4 * (3 * (N : ℝ)) ^ 3 ≤ (122000 * κ) ^ 4 * (m : ℝ) ^ 3 := by
    calc (7 / 2 * (m / n) * A) ^ 4 * (3 * (N : ℝ)) ^ 3 ≤ X ^ 4 * (((4 * N : ℕ) : ℝ) - 1) ^ 3 := by
          gcongr
          push_cast
          linarith
      _ ≤ X₀ ^ 4 * ((m : ℝ) - 1) ^ 3 := key
      _ ≤ (122000 * κ) ^ 4 * (m : ℝ) ^ 3 := by
          have : (0 : ℝ) ≤ m - 1 := by
            have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
            linarith
          gcongr
          linarith
  have k2 : (7 / 2 * m * A) ^ 4 * (3 * (N : ℝ)) ^ 3 ≤ (122000 * (B ^ 2 * N)) ^ 4 * (m : ℝ) ^ 3 := by
    have e1 : 7 / 2 * m * A = 7 / 2 * (m / n) * A * n := by field_simp
    have e2 : B ^ 2 * N = κ * n := by rw [hκ]; field_simp
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right k1 (by positivity : (0 : ℝ) ≤ n ^ 4)
    linarith
  have k3 : (7 / 2) ^ 4 * 27 * (A ^ 4 * m) ≤ 122000 ^ 4 * (B ^ 8 * N) := by
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < m ^ 3 * N ^ 3)
    linarith
  have k4 := pow_le_pow_left₀ (by positivity) k3 2
  have k5 : (0 : ℝ) ≤ B ^ 16 * N ^ 2 := by positivity
  have e1 : ((7 / 2) ^ 4 * 27 * (A ^ 4 * m)) ^ 2 =
      ((7 / 2) ^ 4 * 27) ^ 2 * (A ^ 8 * (m : ℝ) ^ 2) := by ring
  have e2 : (122000 ^ 4 * (B ^ 8 * N)) ^ 2 = (122000 ^ 4) ^ 2 * (B ^ 16 * (N : ℝ) ^ 2) := by ring
  rw [e1, e2] at k4
  norm_num at k4 ⊢
  linarith

/-- **Decay after the turning point**: at the distance `m` a near solution bounded by `B` has size
at most `B (N / m) ^ (1/8)`, up to a constant, where `N ^ 3` is about `n`. -/
theorem IsNearSolution.right_decay {θ : ℝ} {u : ℕ → ℝ} {n N m : ℕ} {B : ℝ}
    (hu : IsNearSolution θ u) (h : 6 * n * θ = π) (hN : 64 ≤ N) (hNn : N ^ 3 ≤ n)
    (hnN : n ≤ 2 * N ^ 3) (hB1 : 1 ≤ B) (hB : ∀ j ≤ 3 * n, |u j| ≤ B) (hm : 4 * N ≤ m)
    (hmn : m ≤ n) :
    u (2 * n + m) ^ 16 * m ^ 2 ≤ 10 ^ 43 * B ^ 16 * N ^ 2 := by
  have hn64 : 4096 * N ≤ n := by
    refine le_trans ?_ hNn
    have := Nat.mul_le_mul (Nat.mul_le_mul hN hN) (le_refl N)
    calc 4096 * N = 64 * 64 * N := by ring
      _ ≤ N * N * N := this
      _ = N ^ 3 := by ring
  have hθ := mesh_pos (by omega) h
  have hθn := mesh_lt h
  have hn0 : (4000 : ℝ) < n := by exact_mod_cast (by omega : 4000 < n)
  have hN0 : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have e16 : u (2 * n + m) ^ 16 = (u (2 * n + m) ^ 2) ^ 8 := by ring
  have hBN : (1 : ℝ) ≤ B ^ 16 * N ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB1) (one_le_pow₀ (by linarith))
  rcases Nat.lt_or_ge n (1000 * (m + 1)) with hc | hc
  · obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₁ = n / 1000 - 1 := ⟨_, rfl⟩
    have key := hu.amplitude_near_le h hN hNn hnN hB1 hB (by omega : 4 * N ≤ m₁) (by omega)
    have h1 : u (2 * n + m) ^ 2 ≤ amplitude θ u (2 * n + m₁) + 4 / n ^ 2 := by
      have h2 : ∀ l, 2 * n + m₁ ≤ l → l + 1 ≤ 3 * n →
          amplitude θ u l ≤ amplitude θ u (2 * n + m₁) + 4 / n ^ 2 := by
        intro l h3 h4
        refine (hu.amplitude_le h (by omega) (by omega) h3 h4).trans (add_le_add le_rfl ?_)
        rw [le_div_iff₀ (by positivity)]
        have h5 : (l : ℝ) - (2 * n + m₁ : ℕ) ≤ n := by
          have : l ≤ n + (2 * n + m₁) := by omega
          have : (l : ℝ) ≤ n + (2 * n + m₁ : ℕ) := by exact_mod_cast this
          linarith
        have h6 : (0 : ℝ) ≤ θ * n := by positivity
        calc 24 * θ ^ 3 * ((l : ℝ) - (2 * n + m₁ : ℕ)) * n ^ 2 ≤ 24 * θ ^ 3 * n * n ^ 2 := by gcongr
          _ = 24 * (θ * n) ^ 3 := by ring
          _ ≤ 24 * (53 / 100) ^ 3 := by gcongr
          _ ≤ 4 := by norm_num
      rcases Nat.lt_or_ge m n with h3 | h3
      · exact (sq_le_amplitude u h (by omega) (by omega) (by omega)).1.trans
          (h2 _ (by omega) (by omega))
      · obtain ⟨l, hl⟩ : ∃ l, 2 * n + m = l + 1 := ⟨2 * n + m - 1, by omega⟩
        rw [hl]
        exact (sq_le_amplitude u h (by omega) (by omega) (by omega)).2.trans
          (h2 _ (by omega) (by omega))
    have hA0 : 0 ≤ amplitude θ u (2 * n + m₁) :=
      (sq_nonneg _).trans (sq_le_amplitude u h (by omega) (by omega) (by omega)).1
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hm₁n : (n : ℝ) ≤ 2000 * m₁ := by exact_mod_cast (by omega : n ≤ 2000 * m₁)
    generalize amplitude θ u (2 * n + m₁) = A at *
    have h3 : (u (2 * n + m) ^ 2) ^ 8 ≤ 2 ^ 7 * (A ^ 8 + (4 / (n : ℝ) ^ 2) ^ 8) :=
      (pow_le_pow_left₀ (sq_nonneg _) h1 8).trans (add_pow_le hA0 (by positivity) 8)
    have h4 : A ^ 8 * (n : ℝ) ^ 2 ≤ 4000000 * (10 ^ 34 * B ^ 16 * N ^ 2) := by
      calc A ^ 8 * (n : ℝ) ^ 2 ≤ A ^ 8 * (2000 * m₁) ^ 2 := by gcongr
        _ = 4000000 * (A ^ 8 * m₁ ^ 2) := by ring
        _ ≤ _ := by gcongr
    have h5 : (4 / (n : ℝ) ^ 2) ^ 8 * (n : ℝ) ^ 2 ≤ 1 := by
      have e : (4 / (n : ℝ) ^ 2) ^ 8 * (n : ℝ) ^ 2 = (4 / n) ^ 8 * (1 / n) ^ 6 := by
        field_simp
      rw [e]
      have a1 : 4 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have a2 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      exact mul_le_one₀ (pow_le_one₀ (by positivity) a1) (by positivity)
        (pow_le_one₀ (by positivity) a2)
    rw [e16]
    calc (u (2 * n + m) ^ 2) ^ 8 * (m : ℝ) ^ 2
        ≤ 2 ^ 7 * (A ^ 8 + (4 / (n : ℝ) ^ 2) ^ 8) * (n : ℝ) ^ 2 := by gcongr
      _ = 2 ^ 7 * (A ^ 8 * (n : ℝ) ^ 2 + (4 / (n : ℝ) ^ 2) ^ 8 * (n : ℝ) ^ 2) := by ring
      _ ≤ 2 ^ 7 * (4000000 * (10 ^ 34 * B ^ 16 * N ^ 2) + 1) := by gcongr
      _ ≤ 10 ^ 43 * B ^ 16 * N ^ 2 := by
          norm_num
          linarith
  · have h1 := (sq_le_amplitude u h (by omega) (by omega : 2 * n + 1 ≤ 2 * n + m) (by omega)).1
    have h2 := hu.amplitude_near_le h hN hNn hnN hB1 hB hm hc
    have h3 : (u (2 * n + m) ^ 2) ^ 8 * (m : ℝ) ^ 2 ≤ amplitude θ u (2 * n + m) ^ 8 * m ^ 2 := by
      gcongr
    rw [e16]
    linarith

end FurtherProofs.FigureEight
