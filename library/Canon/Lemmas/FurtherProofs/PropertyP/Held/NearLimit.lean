/-
Connections on the product of the line with a closed manifold which are exponentially close.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.ProductEnds

/-!
# Exponentially close connections

On the product of the line with a closed three-manifold let two connections be exponentially close.
Then they are near each other, and their difference tends to zero.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.isNear_of_norm_le_exp`: they are near each other.
* `FurtherProofs.PropertyP.IsProductPart.tendsto_sub_of_norm_le_exp`: the difference tends to
  zero.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {A B : Fin 4 → M → ℍ[ℝ]} {K m : ℝ} (h : IsProductPart G f e univ τ R j) (hm : 0 < m)
  (hK : ∀ x, ‖toForm (A - B) x‖ ≤ K * Real.exp (-(m * |τ x|)))
include h hm hK

/-- **The difference of exponentially close connections** tends to zero. -/
theorem IsProductPart.tendsto_sub_of_norm_le_exp (i : Fin 4) :
    Tendsto (fun x => A i x - B i x) (cocompact M) (𝓝 0) := by
  have h1 : Tendsto (fun x => |τ x|) (cocompact M) atTop := tendsto_atTop.2 fun T => by
    filter_upwards [(h.isExhaustion.isCompact_le √(1 + T ^ 2)).compl_mem_cocompact] with x hx
    by_contra! h1
    refine hx (Real.sqrt_le_sqrt ?_)
    have h2 := sq_abs (τ x)
    nlinarith [abs_nonneg (τ x)]
  have h2 : Tendsto (fun x => K * Real.exp (-(m * |τ x|))) (cocompact M) (𝓝 (K * 0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop hm))).const_mul K
  rw [mul_zero] at h2
  exact squeeze_zero_norm (fun x => (PiLp.norm_apply_le (toForm (A - B) x) i).trans (hK x)) h2

/-- **Exponentially close connections** are near each other. -/
theorem IsProductPart.isNear_of_norm_le_exp [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [BoundarylessManifold J N] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E'] [BorelSpace E']
    [MeasurableSpace N] [BorelSpace N] (hf : IsLocalFrameOn J E' ∞ f univ)
    (he : IsLocalFrameOn I E ∞ e univ) (hA : IsConnection I q A) (hB : IsConnection I q B) :
    IsNear e A B where
  memLp_two := by
    refine ((h.memLp_exp hf he hm two_ne_zero ENNReal.ofNat_ne_top).const_mul |K|).of_le
      (hA.continuous_toForm_sub hB).aestronglyMeasurable (ae_of_all _ fun x => (hK x).trans ?_)
    rw [Real.norm_of_nonneg (by positivity), neg_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le
  exists_norm_le := ⟨|K|, fun x => (hK x).trans ((mul_le_mul_of_nonneg_right (le_abs_self K)
    (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg K) (Real.exp_le_one_iff.2
      (neg_nonpos.2 (by positivity)))))⟩

end FurtherProofs.PropertyP
