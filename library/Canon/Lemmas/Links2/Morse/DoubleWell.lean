/-
The double well, a Morse function on the plane with two minima and a saddle.
-/
import Canon.Lemmas.Manifold.Morse

/-!
# The double well

The function `(x² - 1)² + y²` on the plane has compact sublevel sets, two minima of value `0` and a
saddle of value `1`, and no other critical point. It serves as an example in Morse theory.
-/

open Manifold Set
open scoped Manifold ContDiff

namespace Published2.Morse

/-- The double well: it has minima at `(1, 0)` and `(-1, 0)` and a saddle at the origin. -/
def doubleWell (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 - 1) ^ 2 + p.2 ^ 2

/-- The derivative of the double well. -/
theorem hasFDerivAt_doubleWell (p : ℝ × ℝ) : HasFDerivAt doubleWell
    ((4 * p.1 ^ 3 - 4 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).sub_const 1).pow 2
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2
  refine (h1.add h2).congr_fderiv ?_
  ext
  · simp
    ring
  · simp

/-- The critical points are the two minima and the saddle. -/
theorem isCriticalPoint_doubleWell_iff (p : ℝ × ℝ) : IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) doubleWell p ↔
    p.1 * (p.1 ^ 2 - 1) = 0 ∧ p.2 = 0 := by
  rw [isCriticalPoint_iff_fderiv, (hasFDerivAt_doubleWell p).fderiv]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨(hasFDerivAt_doubleWell p).differentiableAt, ?_⟩⟩
  · have := DFunLike.congr_fun h.2 (1, 0)
    simp at this
    linarith
  · have := DFunLike.congr_fun h.2 (0, 1)
    simpa using this
  · rw [h.2, show 4 * p.1 ^ 3 - 4 * p.1 = 4 * (p.1 * (p.1 ^ 2 - 1)) by ring, h.1]
    simp

/-- The second derivative of the double well. -/
theorem chartHessianB_doubleWell (p u v : ℝ × ℝ) : chartHessianB 𝓘(ℝ, ℝ × ℝ) doubleWell p u v =
    (12 * p.1 ^ 2 - 4) * (u.1 * v.1) + 2 * (u.2 * v.2) := by
  have h1 := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 3).const_mul 4).sub
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul 4)).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul 2).smul_const
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  rw [chartHessian_eq_fderiv_fderiv,
    ((h1.add h2).congr_of_eventuallyEq
      (.of_forall fun q => (hasFDerivAt_doubleWell q).fderiv)).fderiv]
  simp
  ring

/-- The double well is a Morse function. -/
theorem isNondegenerate_doubleWell {p : ℝ × ℝ} (hp : IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) doubleWell p) :
    IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) doubleWell p := by
  refine ⟨BoundarylessManifold.isInteriorPoint, hp, fun u hu => ?_⟩
  have hp' : 12 * p.1 ^ 2 - 4 ≠ 0 := fun h => by
    have h1 := ((isCriticalPoint_doubleWell_iff p).1 hp).1
    have h2 : p.1 * (p.1 * (p.1 ^ 2 - 1)) = 0 := by rw [h1, mul_zero]
    nlinarith
  by_cases h : u.1 = 0
  · have h2 : u.2 ≠ 0 := fun h2 => hu (Prod.ext h h2)
    exact ⟨(0, 1), by simpa [chartHessianB_doubleWell] using h2⟩
  · exact ⟨(1, 0), by simpa [chartHessianB_doubleWell] using ⟨hp', h⟩⟩

/-- The saddle has index one. -/
theorem morseIndexB_doubleWell_zero : morseIndexB 𝓘(ℝ, ℝ × ℝ) doubleWell 0 = 1 := by
  rw [morseIndex_eq_sigNeg _ BoundarylessManifold.isInteriorPoint]
  have hQ : QuadraticMap.Equivalent (LinearMap.BilinMap.toQuadraticMap
      (chartHessianB 𝓘(ℝ, ℝ × ℝ) doubleWell 0).toLinearMap₁₂)
      (QuadraticMap.weightedSumSquares ℝ ![(-4 : ℝ), 2]) := by
    refine ⟨⟨(LinearEquiv.finTwoArrow ℝ ℝ).symm, fun p => ?_⟩⟩
    simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, chartHessianB_doubleWell]
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ]
  have : {i : Fin 2 | ![(-4 : ℝ), 2] i < 0} = {0} := by
    ext i
    fin_cases i <;> simp
  rw [this]
  simp

/-- The critical points off the vertical axis have index zero. -/
theorem morseIndexB_doubleWell_of_ne {p : ℝ × ℝ} (hp : IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) doubleWell p)
    (h0 : p.1 ≠ 0) : morseIndexB 𝓘(ℝ, ℝ × ℝ) doubleWell p = 0 := by
  refine morseIndex_eq_zero_of_nonneg fun u => ?_
  have h1 := ((isCriticalPoint_doubleWell_iff p).1 hp).1
  have h2 : p.1 ^ 2 - 1 = 0 := (mul_eq_zero.1 h1).resolve_left h0
  rw [chartHessianB_doubleWell, show 12 * p.1 ^ 2 - 4 = 8 by linarith]
  nlinarith [mul_self_nonneg u.1, mul_self_nonneg u.2]

/-- The part between two levels is compact. -/
theorem isCompact_doubleWell (a b : ℝ) : IsCompact (doubleWell ⁻¹' Icc a b) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_Icc.preimage
      (continuous_iff_continuousAt.2 fun p => (hasFDerivAt_doubleWell p).continuousAt))
    ((Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 2 + |b|)).subset fun p hp => ?_)
  have h1 : (p.1 ^ 2 - 1) ^ 2 + p.2 ^ 2 ≤ |b| := hp.2.trans (le_abs_self b)
  have h2 : p.1 ^ 2 ≤ (2 + |b|) ^ 2 := by
    nlinarith [abs_nonneg b, sq_nonneg (p.1 ^ 2 - 2), sq_nonneg p.2]
  have h3 : p.2 ^ 2 ≤ (2 + |b|) ^ 2 := by nlinarith [abs_nonneg b, sq_nonneg (p.1 ^ 2 - 1)]
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨abs_le_of_sq_le_sq h2 (by positivity), abs_le_of_sq_le_sq h3 (by positivity)⟩

/-- The values at the critical points. -/
theorem doubleWell_eq {p : ℝ × ℝ} (hp : IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) doubleWell p) :
    p = 0 ∧ doubleWell p = 1 ∨ p.1 ≠ 0 ∧ doubleWell p = 0 := by
  obtain ⟨h1, h2⟩ := (isCriticalPoint_doubleWell_iff p).1 hp
  rcases mul_eq_zero.1 h1 with h | h
  · exact Or.inl ⟨Prod.ext h h2, by simp [doubleWell, h, h2]⟩
  · refine Or.inr ⟨fun h0 => ?_, by simp [doubleWell, h, h2]⟩
    rw [h0] at h
    norm_num at h

end Published2.Morse
