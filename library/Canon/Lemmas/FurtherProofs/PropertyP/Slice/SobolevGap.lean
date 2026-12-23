/-
The covariant derivative bounds twisted functions in `L⁴`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CoulombPart
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CovariantProjection
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Lengths

/-!
# The covariant derivative and the inequality of Sobolev

If the covariant derivative of a connection bounds twisted test functions in `L²`, it bounds them in
`L⁴`.  By Kato's inequality the constant does not depend on the connection.

## Main results

* `FurtherProofs.PropertyP.abs_inner_frameDeriv_le`: the length of a function.
* `FurtherProofs.PropertyP.IsTwistedTest.isLengthBound`: the length of a test function.
* `FurtherProofs.PropertyP.HasGap.eLpNorm_four_le`: the estimate.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {A : Fin 4 → M → ℍ[ℝ]} {C S : ℝ≥0}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The length of a function changes at most as fast as the covariant derivative allows. -/
theorem abs_inner_frameDeriv_le (hA : IsConnection I q A) (f : M → ℍ[ℝ]) (i : Fin 4) (x : M) :
    |⟪f x, frameDeriv e i f x⟫| ≤ ‖f x‖ * |‖covDeriv e A f i x‖| := by
  have h2 : ⟪f x, ⁅A i x, f x⁆⟫ = 0 := by
    have h3 := inner_lie_left ((hA i).2.1 x) (f x) (f x)
    rw [real_inner_comm] at h3
    linarith
  have h3 : ⟪f x, frameDeriv e i f x⟫ = ⟪f x, covDeriv e A f i x⟫ := by
    rw [covDeriv, inner_add_right, h2, add_zero]
  rw [h3, abs_norm]
  exact abs_real_inner_le_norm _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The length of a test function changes at most as fast as its covariant derivative. -/
theorem IsTwistedTest.isLengthBound {f : M → ℍ[ℝ]} (hf : IsTwistedTest I q f)
    (hA : IsConnection I q A) : IsLengthBound I e f (covForm e A f) where
  contMDiff := (contDiff_norm_sq ℝ).contMDiff.comp hf.contMDiff
  hasCompactSupport := hf.hasCompactSupport
  abs_frameDeriv_le i x := by
    rw [← abs_norm (covForm e A f x i)]
    exact abs_frameDeriv_norm_sq_le (g := fun i x => ‖covForm e A f x i‖) hf.contMDiff
      (abs_inner_frameDeriv_le hA f) i x

/-- **The covariant derivative bounds twisted test functions in `L⁴`.** -/
theorem HasGap.eLpNorm_four_le (h : HasGap (I := I) e q A C) (hS : IsSobolevPiece I e univ S)
    (hA : IsConnection I q A) {f : M → ℍ[ℝ]} (hf : IsTwistedTest I q f) :
    eLpNorm f 4 (frameVolume e) ≤
      ((S + 1) * (C ^ 2 + 1) : ℝ≥0) * eLpNorm (covForm e A f) 2 (frameVolume e) := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (((hf.isLengthBound hA).eLpNorm_four_sq_le
    hS).trans ((mul_le_mul' le_rfl (add_le_add (pow_le_pow_left' (h f hf) 2) le_rfl)).trans ?_))
  rw [mul_pow, mul_pow, ← add_one_mul, ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  norm_cast
  exact le_self_pow₀ (one_le_mul le_add_self le_add_self) two_ne_zero

end FurtherProofs.PropertyP
