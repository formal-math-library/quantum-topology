import Canon.Lemmas.FreeFermion.Estimate
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The standard profile of the spectral localizer

At scale `μ` the position is `i / μ` and the weight between two sites is the geometric mean of
`√(1 - (i/μ)²)`, cut off at zero. As `μ` grows both vary arbitrarily slowly over a fixed band.
-/

namespace FreeFermion

open Filter Topology

variable {M N : ℕ}

/-- The position of a site at scale `μ`. -/
noncomputable def prof (μ : ℝ) (i : Site M) : ℝ := (i.pos : ℝ) / μ

/-- The cut-off `y ↦ √(max 0 (1 - y²))`. -/
noncomputable def cut (y : ℝ) : ℝ := Real.sqrt (max 0 (1 - y ^ 2))

/-- The cut-off at a site. -/
noncomputable def siteCut (μ : ℝ) (i : Site M) : ℝ := cut (prof μ i)

/-- The weight between two sites. -/
noncomputable def stdWeight (μ : ℝ) (i l : Site M) : ℝ :=
  Real.sqrt (siteCut μ i) * Real.sqrt (siteCut μ l)

/-- The cut-off is continuous. -/
lemma continuous_cut : Continuous cut := by unfold cut; fun_prop

/-- The cut-off lies between zero and one. -/
lemma cut_mem (y : ℝ) : 0 ≤ cut y ∧ cut y ≤ 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (max_le zero_le_one (by nlinarith))⟩

/-- The cut-off vanishes outside the unit interval. -/
lemma cut_eq_zero {y : ℝ} (h : 1 ≤ |y|) : cut y = 0 := by
  rw [cut, max_eq_left, Real.sqrt_zero]
  nlinarith [sq_abs y]

/-- The cut-off and the position together cover the line. -/
lemma one_le_cut_add_abs (y : ℝ) : 1 ≤ |cut y| + |y| := by
  rw [abs_of_nonneg (cut_mem y).1]
  rcases le_total 1 |y| with h | h
  · linarith [(cut_mem y).1]
  · have h0 : 0 ≤ 1 - y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
    rw [cut, max_eq_right h0]
    nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (1 - y ^ 2), sq_abs y, abs_nonneg y]

/-- Positions are odd. -/
lemma prof_siteAct (μ : ℝ) (r : ℤˣ) (i : Site M) :
    prof μ (siteAct r i) = (r : ℤ) * prof μ i := by
  simp [prof, siteAct_pos, mul_div_assoc]

/-- The cut-off is even. -/
lemma siteCut_siteAct (μ : ℝ) (r : ℤˣ) (i : Site M) :
    siteCut μ (siteAct r i) = siteCut μ i := by
  rw [siteCut, prof_siteAct]
  rcases Int.units_eq_one_or r with rfl | rfl <;> simp [siteCut, cut]

/-- The weights are symmetric and even. -/
lemma isWeight_stdWeight (μ : ℝ) : IsWeight (stdWeight (M := M) μ) :=
  ⟨fun _ _ => mul_comm _ _, fun r i l => by simp [stdWeight, siteCut_siteAct]⟩

/-- The cut-off vanishes near the ends of a large enough window. -/
lemma siteCut_eq_zero {μ : ℝ} (hμ : 0 < μ) (hM : μ + N ≤ (M : ℝ)) (i : Site M)
    (hi : (M : ℤ) < |i.pos| + N) : siteCut μ i = 0 := by
  refine cut_eq_zero ?_
  rw [prof, abs_div, abs_of_pos hμ, one_le_div hμ]
  have : (M : ℝ) < |(i.pos : ℝ)| + N := by exact_mod_cast hi
  linarith

/-- The weights vary slowly at a large scale. -/
lemma eventually_slow (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ μ : ℝ in atTop, ∀ (M : ℕ) (i l : Site M), |i.pos - l.pos| ≤ (N : ℤ) →
      |stdWeight μ i l - siteCut μ l| ≤ η ∧ |(prof μ i - prof μ l) * stdWeight μ i l| ≤ η := by
  have hu : UniformContinuous fun y => Real.sqrt (cut y) := by
    have hc : Continuous fun y => Real.sqrt (cut y) := Real.continuous_sqrt.comp continuous_cut
    refine HasCompactSupport.uniformContinuous_of_continuous ?_ hc
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun y hy => ?_
    rw [cut_eq_zero (le_of_lt (not_le.1 fun h => hy (abs_le.1 h))), Real.sqrt_zero]
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 hu η hη
  filter_upwards [eventually_gt_atTop ((N : ℝ) / δ), eventually_ge_atTop ((N : ℝ) / η),
    eventually_gt_atTop (0 : ℝ)] with μ h1 h2 hμ M i l hil
  have hil' : |(i.pos : ℝ) - l.pos| ≤ N := by exact_mod_cast hil
  have hdiff : |prof μ i - prof μ l| ≤ N / μ := by
    rw [prof, prof, ← sub_div, abs_div, abs_of_pos hμ]
    gcongr
  have hs : ∀ y, 0 ≤ Real.sqrt (cut y) ∧ Real.sqrt (cut y) ≤ 1 := fun y =>
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (cut_mem y).2⟩
  constructor
  · have hlt : dist (prof μ i) (prof μ l) < δ := by
      rw [Real.dist_eq]
      refine hdiff.trans_lt ?_
      rw [div_lt_iff₀ hμ, mul_comm, ← div_lt_iff₀ hδ]
      exact h1
    have h := hd hlt
    rw [Real.dist_eq] at h
    have : stdWeight μ i l - siteCut μ l =
        Real.sqrt (siteCut μ l) * (Real.sqrt (siteCut μ i) - Real.sqrt (siteCut μ l)) := by
      simp only [stdWeight, siteCut]
      rw [mul_sub, Real.mul_self_sqrt (cut_mem _).1, mul_comm]
    rw [this, abs_mul]
    simp only [siteCut]
    rw [abs_of_nonneg (hs _).1]
    exact (mul_le_mul (hs _).2 h.le (abs_nonneg _) zero_le_one).trans_eq (one_mul η)
  · have hw : |stdWeight μ i l| ≤ 1 := by
      simp only [stdWeight, siteCut]
      rw [abs_of_nonneg (mul_nonneg (hs _).1 (hs _).1)]
      exact mul_le_one₀ (hs _).2 (hs _).1 (hs _).2
    rw [abs_mul]
    refine (mul_le_mul hdiff hw (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_one, div_le_iff₀ hμ, mul_comm, ← div_le_iff₀ hη]
    exact h2

end FreeFermion
