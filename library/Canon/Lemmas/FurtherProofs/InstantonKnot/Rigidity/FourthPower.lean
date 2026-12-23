/-
The inequality of Sobolev for sections over closed four-manifolds, with integrals.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Embedding

/-!
# The integral of the fourth power of a section

On a closed four-manifold the inequality of Sobolev holds for the sections of all metric bundles,
with one constant.  So multiplication with a function which is small in `L²` is small against the
first derivatives.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_integral_norm_pow_four_le`: the inequality.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_integral_mul_norm_sq_le`: products with
  functions.
-/

open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot.MetricBundle

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- Smooth sections of a metric bundle over a closed manifold, and their derivatives, are square
integrable. -/
theorem MetricBundle.IsSmooth.integrable_norm_sq_add {n : ℕ} {T : MetricFrame I M n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle T V} {w : M → V} (hw : F.IsSmooth w) :
    Integrable (fun x => ‖w x‖ ^ 2 + ‖F.gradient w x‖ ^ 2) T.volume :=
  (hw.contMDiff_norm_sq.continuous.add
    (isSmooth_gradient hw).contMDiff_norm_sq.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

namespace MetricFrame

variable [T2Space M] [SigmaCompactSpace M]

/-- **The inequality of Sobolev**, with one constant for all metric bundles. -/
theorem exists_integral_norm_pow_four_le (T : MetricFrame I M 4) : ∃ C : ℝ≥0,
    ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (F : MetricBundle T V) {w : M → V}, F.IsSmooth w →
      ∫ x, ‖w x‖ ^ 4 ∂T.volume ≤ C * (∫ x, (‖w x‖ ^ 2 + ‖F.gradient w x‖ ^ 2) ∂T.volume) ^ 2 := by
  obtain ⟨C, hC⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  refine ⟨C, fun {V} _ _ _ F w hw => ?_⟩
  have h1 := hC.lintegral_pow_four_le_of_sq hw.contMDiff_norm_sq
    (HasCompactSupport.of_compactSpace _) (subset_univ _)
    (hw.abs_frameDeriv_norm_sq_le (g := fun i x => ‖F.deriv i w x‖) fun i x => by
      rw [abs_norm]
      exact abs_real_inner_le_norm _ _)
  have i1 := hw.integrable_norm_sq_add
  have h2 : ∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖‖F.deriv i w x‖‖ₑ ^ 2) ∂T.volume =
      ENNReal.ofReal (∫ x, (‖w x‖ ^ 2 + ‖F.gradient w x‖ ^ 2) ∂T.volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    simp only [← ofReal_norm, norm_norm, ENNReal.ofReal_pow (norm_nonneg _), gradient_apply]
  have i2 : Integrable (fun x => ‖w x‖ ^ 4) T.volume := by
    refine ((hw.contMDiff_norm_sq.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).congr (ae_of_all _ fun x => ?_)
    exact (pow_mul _ 2 2).symm
  have h3 : ∫⁻ x, ‖w x‖ₑ ^ 4 ∂T.volume = ENNReal.ofReal (∫ x, ‖w x‖ ^ 4 ∂T.volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun x => by positivity)]
    exact lintegral_congr fun x => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have h4 : 0 ≤ ∫ x, (‖w x‖ ^ 2 + ‖F.gradient w x‖ ^ 2) ∂T.volume :=
    integral_nonneg fun x => by positivity
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow h4]
  exact (h3.symm.trans_le h1).trans_eq (by rw [h2])

/-- **Products with functions** which are small in `L²` are small against the first derivatives. -/
theorem exists_integral_mul_norm_sq_le (T : MetricFrame I M 4) : ∃ C : ℝ≥0,
    ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (F : MetricBundle T V) {w : M → V}, F.IsSmooth w → ∀ {e : M → ℝ}, Continuous e →
      ∫ x, e x * ‖w x‖ ^ 2 ∂T.volume ≤
        C * √(∫ x, e x ^ 2 ∂T.volume) * ∫ x, (‖w x‖ ^ 2 + ‖F.gradient w x‖ ^ 2) ∂T.volume := by
  obtain ⟨C, hC⟩ := T.exists_integral_norm_pow_four_le
  refine ⟨NNReal.sqrt C, fun {V} _ _ _ F w hw e he => ?_⟩
  have hw2 := hw.contMDiff_norm_sq.continuous
  have hK (f : M → ℝ) : HasCompactSupport f := HasCompactSupport.of_compactSpace _
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := T.volume) Real.HolderConjugate.two_two
    (ae_of_all _ fun x => abs_nonneg (e x)) (ae_of_all _ fun x => sq_nonneg ‖w x‖)
    (he.abs.memLp_of_hasCompactSupport (hK _)) (hw2.memLp_of_hasCompactSupport (hK _))
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, sq_abs, ← pow_mul] at h1
  have h2 := Real.sqrt_le_sqrt (hC F hw)
  rw [Real.sqrt_mul C.coe_nonneg, Real.sqrt_sq (integral_nonneg fun x => by positivity)] at h2
  refine (integral_mono ((he.mul hw2).integrable_of_hasCompactSupport (hK _))
    ((he.abs.mul hw2).integrable_of_hasCompactSupport (hK _)) fun x =>
      mul_le_mul_of_nonneg_right (le_abs_self (e x)) (sq_nonneg ‖w x‖)).trans (h1.trans ?_)
  refine (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.coe_sqrt]
  ring

end MetricFrame

end FurtherProofs.InstantonKnot
