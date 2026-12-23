/-
A family of arcs in space that puts a kink into a straight segment.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A kink in a straight segment

For `0 ≤ c ≤ 1` the arc `σ ↦ (σ (1 - 2 c φ σ), c φ σ, c σ φ σ)`, where `φ` is the even bump
`Knot.kinkBump` supported in `[-1, 1]` with value `1` at `0`, is embedded in space (its first
coordinate plus twice its height is `σ`), is the
straight line for `c = 0` and outside `[-1, 1]`, and for `c = 1` projects to the plane of the
first two coordinates as an immersed arc with exactly one double point, a transversal one, at the
two parameters `± σ₀` with `φ σ₀ = 1 / 2`.

## Main results

* `Knot.eq_of_kink_eq`: the arcs are embedded.
* `Knot.kink_deriv_ne_zero`, `Knot.kink_planeDeriv_ne_zero`: they are immersed, the last one
  also in the plane.
* `Knot.kink_double`: the double point of the projection is one and transversal.
* `Knot.exists_kink_double`: it exists.
-/

open scoped ContDiff Topology

noncomputable section

namespace Knot

/-- The even bump of the kink: zero outside `(-1, 1)`, strictly decreasing in `|σ|` inside, and
`1` at `0`. -/
def kinkBump (σ : ℝ) : ℝ := expNegInvGlue (1 - σ ^ 2) * Real.exp 1

/-- The first coordinate of the kink. -/
def kinkX (c σ : ℝ) : ℝ := σ * (1 - 2 * c * kinkBump σ)

/-- The second coordinate of the kink. -/
def kinkY (c σ : ℝ) : ℝ := c * kinkBump σ

/-- The height of the kink. -/
def kinkZ (c σ : ℝ) : ℝ := c * σ * kinkBump σ

/-- The bump is smooth. -/
theorem contDiff_kinkBump : ContDiff ℝ ∞ kinkBump :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).mul contDiff_const

/-- The first coordinate of the kink is smooth in both variables. -/
theorem contDiff_kinkX : ContDiff ℝ ∞ fun q : ℝ × ℝ => kinkX q.1 q.2 :=
  contDiff_snd.mul (contDiff_const.sub ((contDiff_const.mul contDiff_fst).mul
    (contDiff_kinkBump.comp contDiff_snd)))

/-- The second coordinate of the kink is smooth in both variables. -/
theorem contDiff_kinkY : ContDiff ℝ ∞ fun q : ℝ × ℝ => kinkY q.1 q.2 :=
  contDiff_fst.mul (contDiff_kinkBump.comp contDiff_snd)

/-- The height of the kink is smooth in both variables. -/
theorem contDiff_kinkZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => kinkZ q.1 q.2 :=
  (contDiff_fst.mul contDiff_snd).mul (contDiff_kinkBump.comp contDiff_snd)

/-- The bump is non-negative. -/
theorem kinkBump_nonneg (σ : ℝ) : 0 ≤ kinkBump σ :=
  mul_nonneg (expNegInvGlue.nonneg _) (Real.exp_pos _).le

/-- The bump vanishes outside the open interval from `-1` to `1`. -/
theorem kinkBump_eq_zero {σ : ℝ} (h : 1 ≤ |σ|) : kinkBump σ = 0 := by
  have h1 : (1 : ℝ) ≤ σ ^ 2 := by nlinarith [sq_abs σ, abs_nonneg σ]
  rw [kinkBump, expNegInvGlue.zero_of_nonpos (by linarith), zero_mul]

/-- A number of absolute value below one has square below one. -/
theorem sq_lt_one {σ : ℝ} (h : |σ| < 1) : σ ^ 2 < 1 := by
  nlinarith [sq_abs σ, abs_nonneg σ]

/-- Inside the interval the bump is given by the exponential formula. -/
theorem kinkBump_eq_exp {σ : ℝ} (h : |σ| < 1) :
    kinkBump σ = Real.exp (1 - (1 - σ ^ 2)⁻¹) := by
  have h1 := sq_lt_one h
  rw [kinkBump, expNegInvGlue, if_neg (by linarith), ← Real.exp_add]
  ring_nf

/-- The bump is non-zero exactly inside the interval. -/
theorem kinkBump_ne_zero_iff {σ : ℝ} : kinkBump σ ≠ 0 ↔ |σ| < 1 := by
  refine ⟨fun h => lt_of_not_ge fun h' => h (kinkBump_eq_zero h'), fun h => ?_⟩
  rw [kinkBump_eq_exp h]
  exact (Real.exp_pos _).ne'

/-- The bump is at most one. -/
theorem kinkBump_le_one (σ : ℝ) : kinkBump σ ≤ 1 := by
  rcases lt_or_ge |σ| 1 with h | h
  · rw [kinkBump_eq_exp h, Real.exp_le_one_iff, sub_nonpos]
    exact one_le_inv_iff₀.2 ⟨by linarith [sq_lt_one h], by nlinarith [sq_nonneg σ]⟩
  · rw [kinkBump_eq_zero h]
    exact zero_le_one

/-- The bump is one at zero. -/
@[simp]
theorem kinkBump_zero : kinkBump 0 = 1 := by
  rw [kinkBump_eq_exp (by simp)]
  simp

/-- The bump is even. -/
@[simp]
theorem kinkBump_neg (σ : ℝ) : kinkBump (-σ) = kinkBump σ := by simp [kinkBump]

/-- A positive value of the bump is taken only at two opposite parameters. -/
theorem eq_or_eq_neg_of_kinkBump_eq {σ τ : ℝ} (h : kinkBump σ = kinkBump τ)
    (h0 : kinkBump σ ≠ 0) : σ = τ ∨ σ = -τ := by
  have hσ := kinkBump_ne_zero_iff.1 h0
  have hτ := kinkBump_ne_zero_iff.1 (h ▸ h0)
  rw [kinkBump_eq_exp hσ, kinkBump_eq_exp hτ, Real.exp_eq_exp, sub_right_inj, inv_inj,
    sub_right_inj] at h
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

/-- The derivative of the bump inside its interval. -/
theorem hasDerivAt_kinkBump {σ : ℝ} (h : |σ| < 1) :
    HasDerivAt kinkBump (kinkBump σ * (-(2 * σ) / (1 - σ ^ 2) ^ 2)) σ := by
  have h1 : (1 - σ ^ 2) ≠ 0 := by linarith [sq_lt_one h]
  have h2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * σ)) σ := by
    simpa using ((hasDerivAt_pow 2 σ).const_sub 1)
  have h3 := ((h2.fun_inv h1).const_sub 1).exp
  rw [← kinkBump_eq_exp h] at h3
  refine (h3.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h] with x hx
  exact kinkBump_eq_exp hx

/-- The derivative of the bump vanishes only at zero and outside the interval. -/
theorem deriv_kinkBump_eq_zero_iff {σ : ℝ} : deriv kinkBump σ = 0 ↔ σ = 0 ∨ 1 ≤ |σ| := by
  rcases lt_or_ge |σ| 1 with h | h
  · have h1 : (1 - σ ^ 2) ≠ 0 := by linarith [sq_lt_one h]
    rw [(hasDerivAt_kinkBump h).deriv]
    simp [kinkBump_ne_zero_iff.2 h, h1, not_le.2 h]
  · simp only [h, or_true, iff_true]
    refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => ?_)
    rw [kinkBump_eq_zero h]
    exact kinkBump_nonneg x

/-- The bump has its derivative everywhere. -/
theorem hasDerivAt_kinkBump_deriv (σ : ℝ) : HasDerivAt kinkBump (deriv kinkBump σ) σ :=
  (contDiff_kinkBump.differentiable (by simp) σ).hasDerivAt

/-- The derivative of the first coordinate of the kink. -/
theorem hasDerivAt_kinkX (c σ : ℝ) :
    HasDerivAt (kinkX c) (1 - 2 * c * kinkBump σ - 2 * c * σ * deriv kinkBump σ) σ := by
  have h := (hasDerivAt_id σ).mul (((hasDerivAt_kinkBump_deriv σ).const_mul (2 * c)).const_sub 1)
  exact h.congr_deriv (by simp only [id_eq]; ring)

/-- The derivative of the second coordinate of the kink. -/
theorem hasDerivAt_kinkY (c σ : ℝ) : HasDerivAt (kinkY c) (c * deriv kinkBump σ) σ :=
  (hasDerivAt_kinkBump_deriv σ).const_mul c

/-- The derivative of the height of the kink. -/
theorem hasDerivAt_kinkZ (c σ : ℝ) :
    HasDerivAt (kinkZ c) (c * kinkBump σ + c * σ * deriv kinkBump σ) σ := by
  have h := ((hasDerivAt_id σ).const_mul c).mul (hasDerivAt_kinkBump_deriv σ)
  exact h.congr_deriv (by simp only [id_eq]; ring)

/-- Outside the interval the first coordinate of the kink is the parameter. -/
theorem kinkX_of_one_le {c σ : ℝ} (h : 1 ≤ |σ|) : kinkX c σ = σ := by
  simp [kinkX, kinkBump_eq_zero h]

/-- Outside the interval the second coordinate of the kink vanishes. -/
theorem kinkY_of_one_le {c σ : ℝ} (h : 1 ≤ |σ|) : kinkY c σ = 0 := by
  simp [kinkY, kinkBump_eq_zero h]

/-- Outside the interval the height of the kink vanishes. -/
theorem kinkZ_of_one_le {c σ : ℝ} (h : 1 ≤ |σ|) : kinkZ c σ = 0 := by
  simp [kinkZ, kinkBump_eq_zero h]

/-- Without a kink the first coordinate is the parameter. -/
@[simp]
theorem kinkX_zero_left (σ : ℝ) : kinkX 0 σ = σ := by simp [kinkX]

/-- Without a kink the second coordinate vanishes. -/
@[simp]
theorem kinkY_zero_left (σ : ℝ) : kinkY 0 σ = 0 := by simp [kinkY]

/-- Without a kink the height vanishes. -/
@[simp]
theorem kinkZ_zero_left (σ : ℝ) : kinkZ 0 σ = 0 := by simp [kinkZ]

variable {c σ τ : ℝ}

/-- The kink stays as close to the middle as the segment. -/
theorem abs_kinkX_le (h0 : 0 ≤ c) (h1 : c ≤ 1) (σ : ℝ) : |kinkX c σ| ≤ |σ| := by
  have h2 := mul_le_one₀ h1 (kinkBump_nonneg σ) (kinkBump_le_one σ)
  have h3 := mul_nonneg h0 (kinkBump_nonneg σ)
  rw [kinkX, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg σ) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The second coordinate of the kink is non-negative. -/
theorem kinkY_nonneg (h0 : 0 ≤ c) (σ : ℝ) : 0 ≤ kinkY c σ := mul_nonneg h0 (kinkBump_nonneg σ)

/-- The second coordinate of the kink is at most one. -/
theorem kinkY_le_one (h1 : c ≤ 1) (σ : ℝ) : kinkY c σ ≤ 1 :=
  mul_le_one₀ h1 (kinkBump_nonneg σ) (kinkBump_le_one σ)

/-- The arcs are embedded. -/
theorem eq_of_kink_eq (hx : kinkX c σ = kinkX c τ) (hz : kinkZ c σ = kinkZ c τ) : σ = τ := by
  unfold kinkX at hx
  unfold kinkZ at hz
  linear_combination hx + 2 * hz

/-- The arcs are immersed in space. -/
theorem kink_deriv_ne_zero (c σ : ℝ) :
    ¬ (deriv (kinkX c) σ = 0 ∧ deriv (kinkZ c) σ = 0) := by
  rintro ⟨hx, hz⟩
  rw [(hasDerivAt_kinkX c σ).deriv] at hx
  rw [(hasDerivAt_kinkZ c σ).deriv] at hz
  linarith

/-- The last arc is immersed in the plane. -/
theorem kink_planeDeriv_ne_zero (σ : ℝ) :
    ¬ (deriv (kinkX 1) σ = 0 ∧ deriv (kinkY 1) σ = 0) := by
  rintro ⟨hx, hy⟩
  rw [(hasDerivAt_kinkX 1 σ).deriv] at hx
  rw [(hasDerivAt_kinkY 1 σ).deriv, one_mul] at hy
  rw [hy, mul_zero, sub_zero] at hx
  rcases deriv_kinkBump_eq_zero_iff.1 hy with rfl | h
  · norm_num at hx
  · rw [kinkBump_eq_zero h] at hx
    norm_num at hx

/-- Two different parameters over one point of the plane are opposite, the bump is `1 / 2` there
and the two velocities in the plane are independent. -/
theorem kink_double (hne : σ ≠ τ) (hx : kinkX 1 σ = kinkX 1 τ) (hy : kinkY 1 σ = kinkY 1 τ) :
    τ = -σ ∧ kinkBump σ = 1 / 2 ∧
      deriv (kinkX 1) σ * deriv (kinkY 1) τ - deriv (kinkX 1) τ * deriv (kinkY 1) σ ≠ 0 := by
  have hb : kinkBump σ = kinkBump τ := by simpa [kinkY] using hy
  have h0 : kinkBump σ ≠ 0 := by
    intro h
    have h' : kinkBump τ = 0 := hb ▸ h
    simp [kinkX, h, h'] at hx
    exact hne hx
  obtain h | h := eq_or_eq_neg_of_kinkBump_eq hb h0
  · exact absurd h hne
  obtain rfl : τ = -σ := by rw [h, neg_neg]
  have hσ : σ ≠ 0 := fun h' => hne (by simp [h'])
  have hhalf : kinkBump σ = 1 / 2 := by
    have : σ * (1 - 2 * kinkBump σ) = 0 := by
      simp [kinkX] at hx
      linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hσ
    · linarith
  have hd : deriv kinkBump σ ≠ 0 := fun h' => by
    rcases deriv_kinkBump_eq_zero_iff.1 h' with h'' | h''
    · exact hσ h''
    · exact h0 (kinkBump_eq_zero h'')
  have hneg : deriv kinkBump (-σ) = -deriv kinkBump σ := by
    have h1 : deriv (fun x => kinkBump (-x)) σ = -deriv kinkBump (-σ) := deriv_comp_neg _ _
    rw [show (fun x => kinkBump (-x)) = kinkBump from funext kinkBump_neg] at h1
    linarith
  refine ⟨rfl, hhalf, ?_⟩
  rw [(hasDerivAt_kinkX 1 σ).deriv, (hasDerivAt_kinkX 1 (-σ)).deriv,
    (hasDerivAt_kinkY 1 σ).deriv, (hasDerivAt_kinkY 1 (-σ)).deriv, kinkBump_neg, hneg, hhalf]
  ring_nf
  simp [hσ, hd]

/-- The double point of the last arc exists. -/
theorem exists_kink_double : ∃ σ₀ ∈ Set.Ioo (0 : ℝ) 1,
    kinkX 1 σ₀ = kinkX 1 (-σ₀) ∧ kinkY 1 σ₀ = kinkY 1 (-σ₀) := by
  obtain ⟨σ₀, hσ, h⟩ := intermediate_value_Ioo' zero_le_one
    (contDiff_kinkBump.continuous.continuousOn (s := Set.Icc 0 1))
    (by norm_num [kinkBump_eq_zero] : (1 / 2 : ℝ) ∈ Set.Ioo (kinkBump 1) (kinkBump 0))
  exact ⟨σ₀, hσ, by simp [kinkX, h], by simp [kinkY]⟩

end Knot
