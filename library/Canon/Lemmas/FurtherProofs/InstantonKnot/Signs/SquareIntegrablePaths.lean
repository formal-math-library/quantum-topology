/-
Paths which decay at both ends are square integrable.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay

/-!
# Decaying paths are square integrable

## Main results

* `FurtherProofs.InstantonKnot.memLp_of_mem_weightedBounded`: paths which decay at both ends are
  square integrable.
-/

open Set Filter Manifold MeasureTheory Module UniformSpace
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion NNReal Topology BoundedContinuousFunction
open scoped RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- Paths which decay at both ends are square integrable. -/
theorem memLp_of_mem_weightedBounded {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {x : ℝ → G} {δ : ℝ} (hδ : 0 < δ) (hx : x ∈ weightedBounded (weightExponent (-δ) δ)) :
    MemLp x 2 volume := by
  obtain ⟨hc, ⟨C, hC⟩, C', hC'⟩ := mem_weightedBounded_weightExponent_iff.1 hx
  have h1 : MemLp (fun t : ℝ => max C C' * Real.exp (-δ * |t|)) 2 := by
    refine MemLp.const_mul ?_ _
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine (integrable_exp_neg_abs_time (mul_pos two_pos hδ)).congr (ae_of_all _ fun t => ?_)
    beta_reduce
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, neg_mul, neg_mul, mul_neg, mul_assoc]
  refine h1.of_le hc.aestronglyMeasurable (.of_forall fun t => le_trans ?_ (le_abs_self _))
  rcases le_total t 0 with ht | ht
  · refine (hC t ht).trans ?_
    rw [abs_of_nonpos ht, neg_neg, neg_mul_neg]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · refine (hC' t ht).trans ?_
    rw [abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end FurtherProofs.InstantonKnot
