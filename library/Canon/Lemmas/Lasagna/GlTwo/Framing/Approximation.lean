/-
Boundaries of currents are detected by smooth functions.
-/
import Canon.Lemmas.Lasagna.GlTwo.Framing.Current
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Smoothing test functions

A test function is approximated, with its derivatives and uniformly, by its convolutions with
bumps, which are smooth test functions.  So the boundary rule of a current need only be checked
on smooth test functions.

## Main results

* `Lasagna.GlTwo.HasBoundary.of_contDiff`: the criterion.
-/

open scoped BoundedContinuousFunction ContDiff Convolution
open MeasureTheory Filter Topology

noncomputable section

namespace Lasagna.GlTwo

/-- The average of a function with the weight of a bump at the origin. -/
def bumpAverage (φ : ContDiffBump (0 : R4)) : (R4 →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h => ∫ y, φ.normed volume y * h y
      map_add' := fun h h' => by
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, mul_add]
        exact integral_add
          ((φ.continuous_normed.mul h.continuous).integrable_of_hasCompactSupport
            (φ.hasCompactSupport_normed.mul_right))
          ((φ.continuous_normed.mul h'.continuous).integrable_of_hasCompactSupport
            (φ.hasCompactSupport_normed.mul_right))
      map_smul' := fun c h => by
        simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, RingHom.id_apply,
          ← integral_const_mul]
        exact congrArg (integral volume) (funext fun y => by ring) }
    1 fun h => by
      rw [one_mul]
      refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const ‖h‖)
        (ae_of_all _ fun y => ?_)).trans ?_
      · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (h.norm_coe_le_norm y) (φ.nonneg_normed y)
      · rw [integral_mul_const, φ.integral_normed, one_mul]

theorem conv_bumpAverage_eq (φ : ContDiffBump (0 : R4)) {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) :
    ⇑(conv (bumpAverage φ) hf) =
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ⇑f : R4 → ℝ) := by
  funext x
  simp [bumpAverage, convolution_def]

theorem contDiff_conv_bumpAverage (φ : ContDiffBump (0 : R4)) {f : R4 →ᵇ ℝ}
    (hf : UniformContinuous f) : ContDiff ℝ ∞ (conv (bumpAverage φ) hf) := by
  rw [conv_bumpAverage_eq]
  exact φ.hasCompactSupport_normed.contDiff_convolution_left (n := ⊤) _ φ.contDiff_normed
    f.continuous.locallyIntegrable

/-- The averages over small bumps are uniformly near the function. -/
theorem exists_dist_conv_bumpAverage_le {f : R4 →ᵇ ℝ} (hf : UniformContinuous f) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r > 0, ∀ φ : ContDiffBump (0 : R4), φ.rOut ≤ r → dist (conv (bumpAverage φ) hf) f ≤ ε := by
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuous_iff.1 hf ε hε
  refine ⟨r, hr, fun φ hφ => (BoundedContinuousFunction.dist_le hε.le).2 fun x => ?_⟩
  rw [conv_bumpAverage_eq]
  exact φ.dist_normed_convolution_le f.continuous.aestronglyMeasurable fun y hy =>
    (h ((Metric.mem_ball.1 hy).trans_le hφ)).le

/-- A current has a boundary if the boundary rule holds for the smooth test functions. -/
theorem HasBoundary.of_contDiff {A : Current₂} {b : Current₁} (hanti : ∀ i j, A j i = -A i j)
    (h : ∀ g g', IsTest g g' → ContDiff ℝ ∞ g → ∀ j, ∑ i, A i j (g' i) = b j g) :
    HasBoundary A b := by
  refine ⟨hanti, fun g g' hg j => ?_⟩
  let φ : ℕ → ContDiffBump (0 : R4) := fun n =>
    ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]⟩
  have hlim : ∀ {f : R4 →ᵇ ℝ} (hf : UniformContinuous f),
      Tendsto (fun n => conv (bumpAverage (φ n)) hf) atTop (𝓝 f) := by
    intro f hf
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨r, hr, hd⟩ := exists_dist_conv_bumpAverage_le hf (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun n hn => lt_of_le_of_lt (hd (φ n) ?_) (half_lt_self hε)⟩
    exact le_trans (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)) hN.le
  have h1 : Tendsto (fun n => ∑ i, A i j (conv (bumpAverage (φ n)) (hg.uniform' i))) atTop
      (𝓝 (∑ i, A i j (g' i))) :=
    tendsto_finsetSum _ fun i _ => ((A i j).continuous.tendsto _).comp (hlim (hg.uniform' i))
  have h2 : Tendsto (fun n => b j (conv (bumpAverage (φ n)) hg.uniform)) atTop (𝓝 (b j g)) :=
    ((b j).continuous.tendsto _).comp (hlim hg.uniform)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  exact (h _ _ (hg.conv (bumpAverage (φ n))) (contDiff_conv_bumpAverage _ hg.uniform) j).symm

end Lasagna.GlTwo

end
