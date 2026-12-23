/-
The implicit function theorem for one real equation, with a globally smooth solution.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Reidemeister.Smooth.MovingCurve
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The implicit function theorem with a globally smooth solution

Let `Φ` be a smooth real function of a parameter `p` in a finite-dimensional space and of a real
variable `y`, vanishing at `(p₀, y₀)` with nonzero derivative in `y` there.  By the implicit
function theorem there is a solution `ψ` of `Φ (p, ψ p) = 0` near `p₀`; here the solution is a
smooth function on the whole space of parameters, which solves the equation, and is the only
solution near `y₀`, for the parameters near `p₀`.

## Main statements

* `ParametricMorse.exists_contDiff_implicit`: the implicit function theorem with a globally smooth
  solution.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.RationalSurgery.ParametricMorse

/-- A continuous linear map of the real line to itself that does not vanish at `1` is
invertible. -/
theorem isInvertible_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) : L.IsInvertible :=
  ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L 1) h),
    ContinuousLinearMap.ext_ring (by simp)⟩

/-- The derivative of a smooth function of a parameter and of a real variable in its last
variable is the value of its derivative at the vector `(0, 1)`. -/
theorem deriv_eq_fderiv_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Φ : P × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (p : P) (y : ℝ) :
    deriv (fun y => Φ (p, y)) y = fderiv ℝ Φ (p, y) (0, 1) := by
  have h₁ : HasFDerivAt Φ (fderiv ℝ Φ (p, y)) (p, y) :=
    (hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h₂ : HasDerivAt (fun y : ℝ => (p, y)) ((0 : P), (1 : ℝ)) y :=
    (hasDerivAt_const y p).prodMk (hasDerivAt_id y)
  exact (h₁.comp_hasDerivAt y h₂).deriv

/-- The implicit function theorem with a globally smooth solution: if `Φ` is smooth, vanishes at
`(p₀, y₀)` and has nonzero derivative in its last variable there, then there is a smooth function
`ψ` with `ψ p₀ = y₀` such that for `p` within `ε` of `p₀` the number `ψ p` is the only zero of
`Φ (p, ·)` within `δ` of `y₀`. -/
theorem exists_contDiff_implicit {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {Φ : P × ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {p₀ : P} {y₀ : ℝ}
    (h0 : Φ (p₀, y₀) = 0) (hd : deriv (fun y => Φ (p₀, y)) y₀ ≠ 0) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (ψ : P → ℝ) (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧ δ ≤ δ₀ ∧ ContDiff ℝ ∞ ψ ∧ ψ p₀ = y₀ ∧
      ∀ p, dist p p₀ < ε → |ψ p - y₀| < δ ∧ Φ (p, ψ p) = 0 ∧
        ∀ y, |y - y₀| < δ → Φ (p, y) = 0 → y = ψ p := by
  -- the derivative in the last variable does not vanish on a box around `(p₀, y₀)`
  have hg : Continuous fun q : P × ℝ => fderiv ℝ Φ q (0, 1) :=
    (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hg0 : fderiv ℝ Φ (p₀, y₀) (0, 1) ≠ 0 := by rwa [← deriv_eq_fderiv_apply hΦ]
  obtain ⟨r, hr, hbox⟩ : ∃ r > 0, ∀ q : P × ℝ, dist q (p₀, y₀) < r →
      fderiv ℝ Φ q (0, 1) ≠ 0 :=
    Metric.eventually_nhds_iff.1 (hg.continuousAt.eventually_ne hg0)
  have hinv : ∀ q : P × ℝ, fderiv ℝ Φ q (0, 1) ≠ 0 →
      (fderiv ℝ Φ q ∘L ContinuousLinearMap.inr ℝ P ℝ).IsInvertible := fun q hq =>
    isInvertible_of_apply_one_ne_zero (by simpa using hq)
  -- the local solution, in a box inside the first one
  obtain ⟨ψ₁, hψ₁0, -, -, hψ₁⟩ := Reidemeister.Smooth.exists_implicit (n := ∞)
    (hΦ.contDiffAt (x := (p₀, y₀))) (by simp) (hinv _ hg0)
  obtain ⟨δ, hδ, hδle, ε₁, hε₁, hsol⟩ := hψ₁ (min δ₀ r) (lt_min hδ₀ hr)
  have hε₂ : 0 < min ε₁ r := lt_min hε₁ hr
  -- the local solution is smooth at every point of the box
  have hsmooth : ∀ p₁, dist p₁ p₀ < min ε₁ r → ContDiffAt ℝ ∞ ψ₁ p₁ := by
    intro p₁ hp₁
    obtain ⟨h₁, h₂, -⟩ := hsol p₁ (hp₁.trans_le (min_le_left _ _))
    have hq : fderiv ℝ Φ (p₁, ψ₁ p₁) (0, 1) ≠ 0 := hbox _ (by
      rw [Prod.dist_eq]
      exact max_lt (hp₁.trans_le (min_le_right _ _))
        (h₁.trans_le (hδle.trans (min_le_right _ _))))
    obtain ⟨ψ₂, hψ₂0, hψ₂c, -, hψ₂⟩ := Reidemeister.Smooth.exists_implicit (n := ∞)
      (hΦ.contDiffAt (x := (p₁, ψ₁ p₁))) (by simp) (hinv _ hq)
    obtain ⟨δ', -, -, ε', hε', hsol'⟩ := hψ₂ 1 one_pos
    refine hψ₂c.congr_of_eventuallyEq ?_
    have e₁ : ∀ᶠ x in 𝓝 p₁, dist x p₀ < ε₁ :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 (hp₁.trans_le (min_le_left _ _)))
    have e₂ : ∀ᶠ x in 𝓝 p₁, dist x p₁ < ε' := Metric.ball_mem_nhds p₁ hε'
    have e₃ : ∀ᶠ x in 𝓝 p₁, dist (ψ₂ x) y₀ < δ := by
      have hc : Tendsto ψ₂ (𝓝 p₁) (𝓝 (ψ₁ p₁)) := by
        have h : ψ₂ p₁ = ψ₁ p₁ := hψ₂0
        rw [← h]
        exact hψ₂c.continuousAt
      exact hc.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 h₁))
    filter_upwards [e₁, e₂, e₃] with x hx₁ hx₂ hx₃
    exact ((hsol x hx₁).2.2 (ψ₂ x) hx₃ ((hsol' x hx₂).2.1.trans h₂)).symm
  -- the global solution: the local one, cut off by a bump function
  let b : ContDiffBump p₀ := ⟨min ε₁ r / 3, 2 * min ε₁ r / 3, by positivity, by linarith⟩
  refine ⟨fun p => y₀ + b p * (ψ₁ p - y₀), min ε₁ r / 3, δ, by positivity, hδ,
    hδle.trans (min_le_left _ _), ?_, ?_, fun p hp => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : dist p p₀ < min ε₁ r
    · exact contDiffAt_const.add (b.contDiffAt.mul ((hsmooth p hp).sub contDiffAt_const))
    · have hopen : IsOpen {x : P | 2 * min ε₁ r / 3 < dist x p₀} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hev : ∀ᶠ x in 𝓝 p, 2 * min ε₁ r / 3 < dist x p₀ :=
        hopen.mem_nhds (show 2 * min ε₁ r / 3 < dist p p₀ by linarith [not_lt.1 hp])
      refine (contDiffAt_const (c := y₀)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with x hx
      have hbx : b x = 0 := b.zero_of_le_dist hx.le
      rw [hbx, zero_mul, add_zero]
  · have h : ψ₁ p₀ = y₀ := hψ₁0
    simp only [h, sub_self, mul_zero, add_zero]
  · have hb : b p = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall.2 hp.le)
    obtain ⟨h₁, h₂, h₃⟩ := hsol p
      (lt_of_lt_of_le (by linarith : dist p p₀ < min ε₁ r) (min_le_left _ _))
    simp only [hb, one_mul, add_sub_cancel]
    exact ⟨by rwa [← Real.dist_eq], h₂.trans h0,
      fun y hy hy0 => h₃ y (by rwa [Real.dist_eq]) (hy0.trans h0.symm)⟩

end FurtherProofs.RationalSurgery.ParametricMorse
