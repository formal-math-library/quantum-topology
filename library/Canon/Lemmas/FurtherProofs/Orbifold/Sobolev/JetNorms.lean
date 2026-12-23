/-
The norms of sections of class `L²_1` over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Piece

/-!
# Norms of sections of class `L²_1` over orbifolds

The norm of a smooth section with its covariant derivative is comparable to the integral of the size
of its covariant derivatives.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsJet.enorm_jetValue_sq`: the norm of the section.
* `FurtherProofs.Orbifold.MetricBundle.IsJet.enorm_sq_le`,
  `FurtherProofs.Orbifold.MetricBundle.IsJet.lintegral_le`: the norm with the derivative.
-/

open scoped ENNReal
open MeasureTheory
open FurtherProofs.PropertyP (eLpNorm_pow_eq_lintegral)

namespace FurtherProofs.Orbifold.MetricBundle.IsJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {w : M → V} {J : F.jets}

/-- **The norm of the section** of a pair. -/
theorem enorm_jetValue_sq (h : F.IsJet J.1 w) :
    ‖F.jetValue J‖ₑ ^ 2 = ∫⁻ x, F.orderSize 0 w x ^ 2 ∂T.volume := by
  rw [Lp.enorm_def]
  exact (congrArg (· ^ 2) (eLpNorm_congr_ae h.fst_ae_eq)).trans (eLpNorm_pow_eq_lintegral w _ 2)

variable [I.Boundaryless]

/-- The norm of a pair. -/
private theorem enorm_sq (h : F.IsJet J.1 w) :
    ‖J‖ₑ ^ 2 = ∫⁻ x, (‖w x‖ₑ ^ 2 + ‖F.gradient w x‖ₑ ^ 2) ∂T.volume := by
  have h1 : ‖J‖ₑ ^ 2 = ‖J.1.fst‖ₑ ^ 2 + ‖J.1.snd‖ₑ ^ 2 := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have h2 : Measurable fun x => ‖w x‖ₑ ^ 2 := (measurable_orderSize 0 h.isSmooth).pow_const 2
  rw [h1, Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae h.fst_ae_eq, eLpNorm_congr_ae h.snd_ae_eq,
    lintegral_add_left h2]
  exact congrArg₂ (· + ·) (eLpNorm_pow_eq_lintegral w _ 2)
    (eLpNorm_pow_eq_lintegral (F.gradient w) _ 2)

/-- **The norm of a pair** is at most the size of the section with its derivative. -/
theorem enorm_sq_le (h : F.IsJet J.1 w) :
    ‖J‖ₑ ^ 2 ≤ ∫⁻ x, F.orderSize 1 w x ^ 2 ∂T.volume := by
  rw [h.enorm_sq]
  refine lintegral_mono fun x => ?_
  rw [orderSize_succ, orderSize_zero, add_sq]
  exact add_le_add le_self_add le_rfl

/-- The size of a section with its derivative is at most twice the norm of the pair. -/
theorem lintegral_le (h : F.IsJet J.1 w) :
    ∫⁻ x, F.orderSize 1 w x ^ 2 ∂T.volume ≤ 2 * ‖J‖ₑ ^ 2 := by
  rw [h.enorm_sq, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun x => ?_
  have h1 := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖w x‖ₑ ‖F.gradient w x‖ₑ one_le_two
  norm_num at h1
  exact h1

end FurtherProofs.Orbifold.MetricBundle.IsJet
