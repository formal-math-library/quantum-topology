import Canon.Lemmas.FurtherProofs.FigureEightGrowth.Energy
import Canon.Lemmas.FurtherProofs.FigureEightGrowth.TurningPoint

/-!
# Near solutions of the recursion of the figure-eight knot

The deviation of the coloured Jones values of the figure-eight knot from their smooth part satisfies
a homogeneous linear recursion up to a small error.  This file states the recursion for an arbitrary
sequence, in terms of its slopes and of its energy.

## Main definitions

* `FurtherProofs.FigureEight.IsNearSolution`: the recursion with its error.
* `FurtherProofs.FigureEight.slope`, `FurtherProofs.FigureEight.bend`: the slopes and their
  growth.
* `FurtherProofs.FigureEight.energy`, `FurtherProofs.FigureEight.amplitude`: the energy and the
  square of the amplitude.

## Main results

* `FurtherProofs.FigureEight.IsNearSolution.exists_slope_error`: the recursion of the slopes.
* `FurtherProofs.FigureEight.IsNearSolution.sonin`: Sonin's inequality.
-/

open Real

namespace FurtherProofs.FigureEight

/-- A sequence satisfies the homogeneous recursion of the figure-eight knot with the step `θ` up to
an error of size `θ ^ 2`, which is smaller near the middle colour. -/
def IsNearSolution (θ : ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ l : ℕ, sin ((2 * l + 1) * θ) ≠ 0 → sin ((2 * (l + 1 : ℕ) + 1) * θ) ≠ 0 →
    ∃ η : ℝ, |η| ≤ 24 * θ ^ 2 * |cos ((l + 1 : ℕ) * θ)| ∧
      (u (l + 2) - turn θ ((2 * (l + 1 : ℕ) + 1) * θ) * u (l + 1)) /
          sin ((2 * (l + 1 : ℕ) + 1) * θ) =
        (turn θ ((2 * l + 1) * θ) * u (l + 1) - u l) / sin ((2 * l + 1) * θ) + η

/-- The deviation of the coloured Jones values is such a sequence. -/
theorem isNearSolution_deviation {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) :
    IsNearSolution θ (deviation θ) :=
  fun l h0 h1 => exists_deviation_error hθ hθ1 l h0 h1

/-- The negative of a near solution is a near solution. -/
theorem IsNearSolution.neg {θ : ℝ} {u : ℕ → ℝ} (hu : IsNearSolution θ u) :
    IsNearSolution θ (-u) := by
  intro l h0 h1
  obtain ⟨η, h2, h3⟩ := hu l h0 h1
  refine ⟨-η, by rwa [abs_neg], ?_⟩
  simp only [Pi.neg_apply]
  rw [mul_neg, mul_neg, neg_sub_neg, neg_sub_neg, ← neg_sub, neg_div, h3, ← neg_sub (_ * _),
    neg_div]
  ring

/-- The slope of a sequence at the phase of the colour `l`. -/
noncomputable def slope (θ : ℝ) (u : ℕ → ℝ) (l : ℕ) : ℝ :=
  (u (l + 1) - u l) / sin ((2 * l + 1) * θ)

/-- The growth of the slope at the colour `l`: positive before the turning point. -/
noncomputable def bend (θ : ℝ) (l : ℕ) : ℝ :=
  (turn θ ((2 * l + 1) * θ) - 1) / sin ((2 * l + 1) * θ)

/-- A sequence is recovered from its slopes. -/
theorem add_slope {θ : ℝ} (u : ℕ → ℝ) {l : ℕ} (h : sin ((2 * l + 1) * θ) ≠ 0) :
    u (l + 1) = u l + sin ((2 * l + 1) * θ) * slope θ u l := by
  rw [slope, mul_div_cancel₀ _ h]
  ring

/-- The slope of the negative of a sequence. -/
theorem slope_neg (θ : ℝ) (u : ℕ → ℝ) (l : ℕ) : slope θ (-u) l = -slope θ u l := by
  rw [slope, slope, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub, neg_div]

/-- The recursion in terms of the slopes. -/
theorem IsNearSolution.exists_slope_error {θ : ℝ} {u : ℕ → ℝ} (hu : IsNearSolution θ u) (l : ℕ)
    (h0 : sin ((2 * l + 1) * θ) ≠ 0) (h1 : sin ((2 * (l + 1 : ℕ) + 1) * θ) ≠ 0) :
    ∃ η : ℝ, |η| ≤ 24 * θ ^ 2 ∧
      slope θ u (l + 1) = slope θ u l + (bend θ l + bend θ (l + 1)) * u (l + 1) + η := by
  obtain ⟨η, h2, h3⟩ := hu l h0 h1
  refine ⟨η, h2.trans (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)), ?_⟩
  rw [slope, slope, bend, bend]
  rw [sub_div, sub_div, mul_comm (turn _ _), mul_comm (turn _ _), mul_div_assoc,
    mul_div_assoc] at h3
  rw [sub_div, sub_div, sub_div, sub_div]
  linear_combination h3

/-- Before the turning point the slope grows in proportion to the distance. -/
theorem bend_ge {θ : ℝ} {n j k : ℕ} (h : 6 * n * θ = π) (hn : 2 ≤ n) (hk : 0 < k) (h1 : n ≤ 2 * j)
    (h2 : 4 * j + 3 * k + 4 ≤ 8 * n) :
    (k : ℝ) / (10 * n) ≤ bend θ j + bend θ (j + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2' : 4 * (j : ℝ) + 3 * k + 4 ≤ 8 * n := by exact_mod_cast h2
  have e1 := left_turn h hn h1 (by omega)
  have e2 := left_turn (l := j + 1) h hn (by omega) (by omega)
  have e3 : 3 / 4 * ((k : ℝ) / n) ≤ (2 * n - j) / n := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hn0]
    linarith
  have e4 : 3 / 4 * ((k : ℝ) / n) ≤ (2 * n - (j + 1 : ℕ)) / n := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hn0]
    push_cast
    linarith
  have e5 : (k : ℝ) / (10 * n) = (k : ℝ) / n / 10 := by field_simp
  have e6 : (0 : ℝ) ≤ k / n := by positivity
  rw [bend, bend, e5]
  linarith

/-- Near the turning point the slope changes slowly. -/
theorem abs_bend_le {θ : ℝ} {n l M : ℕ} (h : 6 * n * θ = π) (hn : 2 ≤ n) (h1 : n ≤ 2 * l)
    (h2 : 2 * l + 1 ≤ 5 * n) (hM : |(l : ℝ) - 2 * n| + 1 ≤ M) :
    |bend θ l| ≤ 10 * (M / n) := by
  have h3 := abs_turn_le h hn h1 h2
  have h4 : bend θ l = -((1 - turn θ ((2 * l + 1) * θ)) / sin ((2 * l + 1) * θ)) := by
    rw [bend]; ring
  rw [h4, abs_neg]
  refine h3.trans ?_
  gcongr

/-- Near the turning point the slope of a bounded near solution decreases slowly. -/
theorem IsNearSolution.slope_sub_le {θ : ℝ} {u : ℕ → ℝ} {n l M : ℕ} {B : ℝ}
    (hu : IsNearSolution θ u) (h : 6 * n * θ = π) (hn : 2 ≤ n) (hB1 : 1 ≤ B)
    (h1 : n ≤ 2 * l) (h2 : 2 * l + 3 ≤ 5 * n) (hl : 2 * n + 1 ≤ l + M)
    (hl' : l + 2 ≤ 2 * n + M) (hB : |u (l + 1)| ≤ B) :
    slope θ u l - 27 * (B * (M / n)) ≤ slope θ u (l + 1) := by
  have hθ := mesh_pos (by omega) h
  have hθn := mesh_lt h
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hl1 : 2 * (n : ℝ) + 1 ≤ l + M := by exact_mod_cast hl
  have hl2 : (l : ℝ) + 2 ≤ 2 * n + M := by exact_mod_cast hl'
  obtain ⟨η, e1, e2⟩ := hu.exists_slope_error l
    (lt_of_lt_of_le (by norm_num) (half_le_sin h (by omega) h1 (by omega))).ne'
    (lt_of_lt_of_le (by norm_num) (half_le_sin h (by omega) (by omega : n ≤ 2 * (l + 1))
      (by omega))).ne'
  have b1 : |bend θ l| ≤ 10 * (M / n) := by
    refine abs_bend_le h hn h1 (by omega) ?_
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> linarith
  have b2 : |bend θ (l + 1)| ≤ 10 * (M / n) := by
    refine abs_bend_le h hn (by omega) (by omega) ?_
    rw [← le_sub_iff_add_le, abs_le]
    push_cast
    constructor <;> linarith
  have b3 : |(bend θ l + bend θ (l + 1)) * u (l + 1)| ≤ 20 * (M / n) * B := by
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hB (abs_nonneg _) (by positivity)
  have b4 : 24 * θ ^ 2 ≤ 7 * (B * (M / n)) := by
    have h3 : θ ^ 2 ≤ 7 / 24 / n := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h4 : 1 / (n : ℝ) ≤ B * (M / n) := by
      rw [mul_div_assoc']
      gcongr
      exact one_le_mul_of_one_le_of_one_le hB1 hM1
    have h5 : 7 / 24 / (n : ℝ) = 7 / 24 * (1 / n) := by ring
    linarith
  have b5 := (abs_le.1 b3).1
  have b6 := (abs_le.1 e1).1
  rw [e2]
  linarith

/-- The second coordinate of the plane in which the recursion turns. -/
noncomputable def velocity (θ : ℝ) (u : ℕ → ℝ) (l : ℕ) : ℝ :=
  (u (l + 1) - turn θ ((2 * l + 1) * θ) * u l) / sin ((2 * l + 1) * θ)

/-- The energy of a sequence at the colour `l`. -/
noncomputable def energy (θ : ℝ) (u : ℕ → ℝ) (l : ℕ) : ℝ :=
  velocity θ u l ^ 2 + stiffness θ ((2 * l + 1) * θ) * u l ^ 2

/-- The square of the amplitude of a sequence at the colour `l`. -/
noncomputable def amplitude (θ : ℝ) (u : ℕ → ℝ) (l : ℕ) : ℝ :=
  energy θ u l / stiffness θ ((2 * l + 1) * θ)

/-- The velocity and the slope. -/
theorem velocity_eq (θ : ℝ) (u : ℕ → ℝ) (l : ℕ) :
    velocity θ u l = slope θ u l - bend θ l * u l := by
  rw [velocity, slope, bend]
  ring

/-- The energy in the coordinates after the turn. -/
theorem energy_eq {θ : ℝ} (u : ℕ → ℝ) {l : ℕ} (h : sin ((2 * l + 1) * θ) ≠ 0) :
    energy θ u l = ((turn θ ((2 * l + 1) * θ) * u (l + 1) - u l) / sin ((2 * l + 1) * θ)) ^ 2 +
      stiffness θ ((2 * l + 1) * θ) * u (l + 1) ^ 2 :=
  energy_transfer h (turn_sq_add θ _)

/-- Sonin's inequality for a near solution. -/
theorem IsNearSolution.sonin {θ : ℝ} {u : ℕ → ℝ} (hu : IsNearSolution θ u) {l : ℕ}
    (h0 : sin ((2 * l + 1) * θ) ≠ 0) (h1 : sin ((2 * (l + 1 : ℕ) + 1) * θ) ≠ 0)
    (hD : 0 < stiffness θ ((2 * l + 1) * θ))
    (hD' : stiffness θ ((2 * l + 1) * θ) < stiffness θ ((2 * (l + 1 : ℕ) + 1) * θ)) :
    amplitude θ u (l + 1) ≤ amplitude θ u l +
        (24 * θ ^ 2 * |cos ((l + 1 : ℕ) * θ)|) ^ 2 /
          (stiffness θ ((2 * (l + 1 : ℕ) + 1) * θ) - stiffness θ ((2 * l + 1) * θ)) := by
  obtain ⟨η, h2, h3⟩ := hu l h0 h1
  have h4 : velocity θ u (l + 1) = (turn θ ((2 * l + 1) * θ) * u (l + 1) - u l) /
      sin ((2 * l + 1) * θ) + η := h3
  rw [amplitude, amplitude, energy, h4, energy_eq u h0]
  refine (sonin_step hD hD').trans ?_
  have h5 : η ^ 2 ≤ (24 * θ ^ 2 * |cos ((l + 1 : ℕ) * θ)|) ^ 2 := by
    rw [← sq_abs η]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h6 := sub_pos.2 hD'
  gcongr

end FurtherProofs.FigureEight
