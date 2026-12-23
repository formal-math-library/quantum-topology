/-
The functions of layers of loops are bounded.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Function

/-!
# Bounded functions

## Main results

* `FurtherProofs.PropertyP.LoopLayer.exists_abs_function_oddTerm_le`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The function of an odd term is bounded**, as it only depends on the holonomy. -/
theorem LoopLayer.exists_abs_function_oddTerm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [CompactSpace N] [BoundarylessManifold I N]
    [MeasurableSpace N] [BorelSpace N] {e : Fin 3 → (x : N) → TangentSpace I x} {G : Type*}
    [Group G] [MulAction G N] {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]}
    (L : LoopLayer he q) (ht : IsTwist e q) (c : ℕ →₀ ℝ) (hs : L.speed ≠ 0) :
    ∃ β, ∀ A, IsConnection I q A → |(L.oddTerm ht c).function A| ≤ β := by
  have := isLocallyFiniteMeasure_frameVolume he
  refine ⟨|L.speed|⁻¹ * ∫ x, ‖L.weight x‖ * c.sum (fun k a => |a / k| * 2) ∂frameVolume e,
    fun A hA => ?_⟩
  rw [le_inv_mul_iff₀ (abs_pos.2 hs), ← abs_mul, speed_mul_function_oddTerm ht c hA]
  have h0 : Integrable (fun x => ‖L.weight x‖ * c.sum fun k a => |a / k| * 2) (frameVolume e) :=
    (L.contMDiff_weight.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (Real.norm_eq_abs _).symm.trans_le
    (MeasureTheory.norm_integral_le_of_norm_le h0 (.of_forall fun x => ?_))
  rw [norm_mul]
  by_cases hx : x ∈ L.region
  · have h1 : ∀ k : ℕ, |(L.holonomy A x ^ k).re| ≤ 1 := fun k => by
      refine (abs_re_le_norm _).trans_eq ?_
      rw [norm_pow, holonomy, (isImaginaryPath_along hA hx).norm_transport, one_pow]
    refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun k _ => ?_) (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) (abs_nonneg _)
    constructor <;> linarith [(abs_le.1 (h1 k)).1, (abs_le.1 (h1 k)).2]
  · rw [L.weight_eq_zero hx, norm_zero, zero_mul, zero_mul]

end FurtherProofs.PropertyP
