/-
The plane curve drawn along a closed plane curve by the levels of the pattern.
-/
import Canon.Lemmas.Diagram.Parallel
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.TrefoilDouble.Levels

/-!
# The plane curve of the drawn double

The drawn pattern, carried along a closed plane curve `γ` at the scale `ε`, is seen as the curve
that runs at the parameter `m + squeeze k (swing s)` on the parallel of `γ` at the level
`ε * level s`.

## Main definitions and results

* `Knot.TrefoilDouble.planeCurve`: this curve.
* `Knot.TrefoilDouble.hasDerivAt_planeCurve`: its velocity.
* `Knot.TrefoilDouble.planeCurve_deriv_ne_zero`: it is immersed at small scales.
-/

open scoped ContDiff
open Real Diagram

noncomputable section

namespace Knot.TrefoilDouble

variable {γ : ℝ → EuclideanSpace ℝ (Fin 2)}

/-- The parameter on `γ` of the drawn pattern. -/
def position (m k s : ℝ) : ℝ := m + squeeze k (swing s)

/-- The velocity of the parameter. -/
def positionSpeed (k s : ℝ) : ℝ := deriv (squeeze k) (swing s) * (101 * π / 100 * cos s)

/-- The curve along `γ`. -/
def planeCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ε m k s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  parallel γ (ε * level s) (position m k s)

/-- The slope of the parameter. -/
theorem hasDerivAt_position (m : ℝ) {k : ℝ} (hk : |k| < 1) (s : ℝ) :
    HasDerivAt (position m k) (positionSpeed k s) s :=
  (((hasDerivAt_squeeze hk _).differentiableAt.hasDerivAt).comp s (hasDerivAt_swing s)).const_add m

/-- Parameters at which the pattern is over points a period apart have equal slopes of
`squeeze`. -/
theorem deriv_squeeze_congr {k : ℝ} (hk : |k| < 1) {θ θ' : ℝ} {n : ℤ}
    (h : θ - θ' = n * (2 * π)) : deriv (squeeze k) θ = deriv (squeeze k) θ' := by
  rw [(hasDerivAt_squeeze hk θ).deriv, (hasDerivAt_squeeze hk θ').deriv,
    show θ = θ' + n * (2 * π) by linarith, cos_add_int_mul_two_pi]

/-- The velocity of a parallel. -/
theorem hasDerivAt_parallel (hγ : ContDiff ℝ ∞ γ) (l t : ℝ) :
    HasDerivAt (parallel γ l)
      (deriv γ t + l • deriv (fun u => quarter (deriv γ u)) t) t := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hQ : ContDiff ℝ ∞ fun u => quarter (deriv γ u) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (contDiff_euclidean.1 hd 1).neg
    · exact contDiff_euclidean.1 hd 0
  exact (hγ.differentiable (by simp) t).hasDerivAt.add
    (((hQ.differentiable (by simp) t).hasDerivAt).const_smul l)

/-- The velocity of the curve. -/
theorem hasDerivAt_planeCurve (hγ : ContDiff ℝ ∞ γ) (ε m : ℝ) {k : ℝ} (hk : |k| < 1) (s : ℝ) :
    HasDerivAt (planeCurve γ ε m k)
      (positionSpeed k s • deriv (parallel γ (ε * level s)) (position m k s) +
        (ε * deriv level s) • quarter (deriv γ (position m k s))) s := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hQ : ContDiff ℝ ∞ fun u => quarter (deriv γ u) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (contDiff_euclidean.1 hd 1).neg
    · exact contDiff_euclidean.1 hd 0
  have hG := hasDerivAt_position m hk s
  have h1 := ((hγ.differentiable (by simp) _).hasDerivAt).scomp s hG
  have h2 := ((hQ.differentiable (by simp) _).hasDerivAt).scomp s hG
  have h3 := ((contDiff_level.differentiable (by simp) s).hasDerivAt).const_mul ε
  refine (h1.add (h3.smul h2)).congr_deriv ?_
  rw [(hasDerivAt_parallel hγ _ _).deriv]
  simp only [Function.comp_apply]
  module

/-- At small levels a parallel crosses the quarter turns of the velocity positively. -/
theorem exists_pos_planeDet_parallel_quarter (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * π)) (hne : ∀ t, deriv γ t ≠ 0) :
    ∃ η > 0, ∀ l t, |l| ≤ η →
      0 < planeDet (deriv (parallel γ l) t) (quarter (deriv γ t)) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have hdd : Continuous (deriv (deriv γ)) := (contDiff_infty_iff_deriv.1 hd).2.continuous
  have hQ : ∀ t, deriv (fun u => quarter (deriv γ u)) t = quarter (deriv (deriv γ) t) := by
    intro t
    have h := (hd.differentiable (by simp) t).hasDerivAt
    refine HasDerivAt.deriv ?_
    have h0 := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t h
    have h1 := (EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t h
    refine Knot.hasDerivAt_euclidean_iff.2 fun i => ?_
    fin_cases i
    · exact h1.neg
    · exact h0
  have c0 : ∀ i : Fin 2, Continuous fun t => deriv γ t i := fun i =>
    (EuclideanSpace.proj i).continuous.comp hd.continuous
  have c1 : ∀ i : Fin 2, Continuous fun t => deriv (deriv γ) t i := fun i =>
    (EuclideanSpace.proj i).continuous.comp hdd
  set f : ℝ → ℝ := fun t => deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 with hf
  set g : ℝ → ℝ := fun t =>
    |planeDet (quarter (deriv (deriv γ) t)) (quarter (deriv γ t))| with hg
  have hfc : Continuous f := ((c0 0).pow 2).add ((c0 1).pow 2)
  have hgc : Continuous g := by
    simp only [hg, planeDet, quarter_apply_zero, quarter_apply_one]
    exact (((c1 1).neg.mul (c0 0)).sub ((c1 0).mul (c0 1).neg)).abs
  obtain ⟨t₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 two_pi_pos.le)
    hfc.continuousOn
  obtain ⟨t₁, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 two_pi_pos.le)
    hgc.continuousOn
  have hc : 0 < f t₀ := by
    have : deriv γ t₀ 0 ≠ 0 ∨ deriv γ t₀ 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hne t₀ (by ext i; fin_cases i <;> simp [h.1, h.2])
    simp only [hf]
    rcases this with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (deriv γ t₀ 1)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (deriv γ t₀ 0)]
  have hB : 0 < g t₁ + 1 := by positivity
  refine ⟨f t₀ / (g t₁ + 1), div_pos hc hB, fun l t hl => ?_⟩
  have hd1 : Function.Periodic (deriv γ) (2 * π) := fun u => by
    rw [← deriv_comp_add_const, funext hper]
  have hd2 : Function.Periodic (deriv (deriv γ)) (2 * π) := fun u => by
    rw [← deriv_comp_add_const, funext hd1]
  have hboth : Function.Periodic (fun v => (deriv γ v, deriv (deriv γ) v)) (2 * π) := fun v =>
    Prod.ext (hd1 v) (hd2 v)
  obtain ⟨u, hu, hfu⟩ := hboth.exists_mem_Ico₀ two_pi_pos t
  obtain ⟨e1, e2⟩ : deriv γ t = deriv γ u ∧ deriv (deriv γ) t = deriv (deriv γ) u :=
    Prod.ext_iff.1 hfu
  have hlo : f t₀ ≤ f t := by
    rw [show f t = f u by simp only [hf, e1]]
    exact hmin ⟨hu.1, hu.2.le⟩
  have hhi : g t ≤ g t₁ := by
    rw [show g t = g u by simp only [hg, e1, e2]]
    exact hmax ⟨hu.1, hu.2.le⟩
  have hsmall : |l| * g t < f t := by
    rw [le_div_iff₀ hB] at hl
    have h1 : |l| * g t ≤ |l| * g t₁ := mul_le_mul_of_nonneg_left hhi (abs_nonneg l)
    rcases eq_or_lt_of_le (abs_nonneg l) with h | h
    · rw [← h, zero_mul]; linarith
    · nlinarith
  rw [(hasDerivAt_parallel hγ l t).deriv, hQ]
  have hval : planeDet (deriv γ t + l • quarter (deriv (deriv γ) t)) (quarter (deriv γ t)) =
      f t + l * planeDet (quarter (deriv (deriv γ) t)) (quarter (deriv γ t)) := by
    simp only [planeDet, hf, quarter_apply_zero, quarter_apply_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hval]
  have := neg_abs_le (l * planeDet (quarter (deriv (deriv γ) t)) (quarter (deriv γ t)))
  rw [abs_mul] at this
  linarith

/-- The slope of the level does not vanish where the pattern turns back. -/
theorem deriv_level_ne_zero {s : ℝ} (h : cos s = 0) : deriv level s ≠ 0 := by
  have hs : |sin s| = 1 := by
    rw [← sqrt_sq_eq_abs, sin_sq, h]
    simp
  have hsw : 4 * π / 5 < |swing s| := by
    rw [swing, abs_mul, hs, mul_one, abs_of_pos (by positivity)]
    linarith [pi_pos]
  rw [(hasDerivAt_level_of_le hsw).deriv, h]
  exact mul_ne_zero (deriv_spreadLevel_pos (by norm_num)).ne'
    (fun h0 => by rw [h0, abs_zero] at hs; exact zero_ne_one hs)

/-- The levels are at most one. -/
theorem abs_level_le (s : ℝ) : |level s| ≤ 1 := by
  obtain ⟨h0, h1⟩ := spreadLevel_mem (cos s)
  rw [level, abs_mul, abs_of_pos (show 0 < spreadLevel (cos s) by linarith)]
  exact mul_le_one₀ (abs_cos_le_one _) (by linarith) (by linarith)

/-- At small scales the curve is immersed. -/
theorem planeCurve_deriv_ne_zero (hγ : ContDiff ℝ ∞ γ) {ε η : ℝ} (hε : 0 < ε) (hεη : ε ≤ η)
    (hη : ∀ l t, |l| ≤ η → 0 < planeDet (deriv (parallel γ l) t) (quarter (deriv γ t)))
    (m : ℝ) {k : ℝ} (hk : |k| < 1) (s : ℝ) : deriv (planeCurve γ ε m k) s ≠ 0 := by
  rw [(hasDerivAt_planeCurve hγ ε m hk s).deriv]
  set A := deriv (parallel γ (ε * level s)) (position m k s)
  set Q := quarter (deriv γ (position m k s))
  have hpos : 0 < planeDet A Q := hη _ _ (by
    rw [abs_mul, abs_of_pos hε]
    exact ((mul_le_mul_of_nonneg_left (abs_level_le s) hε.le).trans (mul_one ε).le).trans hεη)
  intro h0
  have hA : positionSpeed k s = 0 := by
    have : planeDet (positionSpeed k s • A + (ε * deriv level s) • Q) Q =
        positionSpeed k s * planeDet A Q := by
      simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h0] at this
    exact (mul_eq_zero.1 (this.symm.trans (by simp [planeDet]))).resolve_right hpos.ne'
  have hc : cos s = 0 := by
    simpa [positionSpeed, (deriv_squeeze_pos hk _).ne', pi_ne_zero] using hA
  rw [hA, zero_smul, zero_add, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact mul_ne_zero hε.ne' (deriv_level_ne_zero hc) h0
  · rw [h0] at hpos
    simp [planeDet] at hpos

end Knot.TrefoilDouble
