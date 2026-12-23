/-
The iterate of the gluing map against composites of the operators of Poincaré series.
-/
import Canon.Lemmas.Kleinian.Gluing.FixedPoint
import Mathlib.Analysis.Complex.Basic

/-!
# Composites of the operators

The coefficients at a point `x` form a normed space `V x` with a map `param x` from it to the
space of structures, the integrable differentials a normed space `Q x` paired with it.  The
gluing map `T` is read in the coefficients as a linear map `A x` whose transpose is the operator
`θ x` of Poincaré series from `Q (T x)` to `Q x`, and the distance is infinitesimally the norm
of the functional on the differentials.

## Main results

* `Kleinian.Gluing.eventually_dist_iterate_le`: a bound on the composite bounds the iterate of `T`
  infinitesimally.
-/

open Filter Topology Function

namespace Kleinian.Gluing

variable {X : Type*} [MetricSpace X] {T : X → X}
variable {Q : X → Type*} [∀ x, NormedAddCommGroup (Q x)] [∀ x, NormedSpace ℂ (Q x)]

/-- The composite of the operators along `n` steps of the orbit of `x`. -/
def composite (θ : ∀ x, Q (T x) →ₗ[ℂ] Q x) : ∀ n x, Q (T^[n] x) →ₗ[ℂ] Q x
  | 0, _ => LinearMap.id
  | n + 1, x => (θ x).comp (composite θ n (T x))

variable {θ : ∀ x, Q (T x) →ₗ[ℂ] Q x}

variable {V : X → Type*} [∀ x, NormedAddCommGroup (V x)]

/-- A bound on the composite of the operators bounds the iterate of `T` infinitesimally: the
coefficients of a nearby point can be chosen of almost its distance, they are carried along the
orbit by the transposes, and the distance is infinitesimally the dual norm. -/
theorem eventually_dist_iterate_le (param : ∀ x, V x → X) (pair : ∀ x, V x → Q x → ℂ)
    (A : ∀ x, V x → V (T x)) (hpair : ∀ x ν φ, ‖pair x ν φ‖ ≤ ‖ν‖ * ‖φ‖)
    (hA : ∀ x ν, ‖A x ν‖ ≤ ‖ν‖) (hadj : ∀ x ν φ, pair (T x) (A x ν) φ = pair x ν (θ x φ))
    (hTparam : ∀ x ν, ‖ν‖ < 1 → T (param x ν) = param (T x) (A x ν))
    (hsurj : ∀ x, ∀ η > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∃ ν, param x ν = y ∧ ‖ν‖ ≤ (1 + η) * dist y x)
    (hdual : ∀ x, ∀ η > (0 : ℝ), ∀ᶠ μ in 𝓝 (0 : V x), ∀ b ≥ (0 : ℝ), (∀ φ, ‖pair x μ φ‖ ≤ b * ‖φ‖) →
      dist (param x μ) x ≤ b + η * ‖μ‖)
    {n : ℕ} {x : X} {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ φ, ‖composite θ n x φ‖ ≤ c * ‖φ‖)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 x, dist (T^[n] y) (T^[n] x) ≤ (c + η) * dist y x := by
  have hcarry : ∀ n x (ν : V x), ‖ν‖ < 1 → ∃ μ : V (T^[n] x), T^[n] (param x ν) = param _ μ ∧
      ‖μ‖ ≤ ‖ν‖ ∧ ∀ φ, pair _ μ φ = pair x ν (composite θ n x φ) := by
    intro n
    induction n with
    | zero => exact fun x ν _ => ⟨ν, rfl, le_rfl, fun φ => rfl⟩
    | succ n ih =>
      intro x ν hν
      obtain ⟨μ, h₁, h₂, h₃⟩ := ih (T x) (A x ν) ((hA x ν).trans_lt hν)
      refine ⟨μ, ?_, h₂.trans (hA x ν), fun φ => ?_⟩
      · exact (congrArg T^[n] (hTparam x ν hν)).trans h₁
      · exact (h₃ φ).trans (hadj x ν _)
  -- small errors
  obtain ⟨η', hη', hη''⟩ : ∃ η' > (0 : ℝ), (c + η') * (1 + η') ≤ c + η := by
    refine ⟨min 1 (η / (c + 2)), lt_min one_pos (by positivity), ?_⟩
    have h1 := min_le_left 1 (η / (c + 2))
    have h2 := mul_le_mul_of_nonneg_left (min_le_right 1 (η / (c + 2)))
      (by linarith : (0 : ℝ) ≤ c + 2)
    rw [mul_div_cancel₀ _ (by linarith : c + 2 ≠ 0)] at h2
    nlinarith [lt_min one_pos (div_pos hη (by linarith : (0 : ℝ) < c + 2))]
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hdual (T^[n] x) η' hη')
  filter_upwards [hsurj x η' hη', Metric.ball_mem_nhds x
    (show 0 < min 1 ρ / (1 + η') by positivity)] with y ⟨ν, hνy, hν⟩ hy
  have hνsmall : ‖ν‖ < min 1 ρ := by
    refine hν.trans_lt ?_
    have := Metric.mem_ball.1 hy
    rwa [lt_div_iff₀' (by positivity)] at this
  obtain ⟨μ, h₁, h₂, h₃⟩ := hcarry n x ν (hνsmall.trans_le (min_le_left _ _))
  have hb : ∀ φ, ‖pair _ μ φ‖ ≤ c * ‖ν‖ * ‖φ‖ := fun φ => by
    rw [h₃ φ, mul_comm c, mul_assoc]
    exact (hpair _ _ _).trans (mul_le_mul_of_nonneg_left (hc φ) (norm_nonneg _))
  have := hball (y := μ) (by
    rw [dist_zero_right]
    exact h₂.trans_lt (hνsmall.trans_le (min_le_right _ _))) _ (by positivity) hb
  calc dist (T^[n] y) (T^[n] x) ≤ c * ‖ν‖ + η' * ‖μ‖ := by rw [← hνy, h₁]; exact this
    _ ≤ c * ‖ν‖ + η' * ‖ν‖ := by
      linarith [mul_le_mul_of_nonneg_left h₂ hη'.le]
    _ = (c + η') * ‖ν‖ := by ring
    _ ≤ (c + η') * ((1 + η') * dist y x) := mul_le_mul_of_nonneg_left hν (by positivity)
    _ ≤ (c + η) * dist y x := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hη'' dist_nonneg

end Kleinian.Gluing
