/-
Inversions of the one-point compactification of a normed space that keep the rays.
-/
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Inversions along the rays

A positive function `N` on a normed space which is homogeneous of degree two gives the inversion
`v ↦ v / N v` of its one-point compactification, which exchanges the origin and the point at
infinity.

## Main definitions and results

* `FurtherProofs.DiscPair.IsGauge`: the functions `N`.
* `FurtherProofs.DiscPair.inversion`: the inversion.
* `FurtherProofs.DiscPair.exists_homeomorph_of_infty`: what fixes infinity is a homeomorphism of
  the space.
-/

noncomputable section

open Set Topology Filter OnePoint

namespace FurtherProofs.DiscPair

/-- The function `N` is continuous, homogeneous of degree two and comparable with the square of the
norm. -/
structure IsGauge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (N : V → ℝ) : Prop where
  continuous : Continuous N
  map_smul : ∀ (a : ℝ) v, N (a • v) = a ^ 2 * N v
  le : ∀ v, ‖v‖ ^ 2 / 2 ≤ N v
  ge : ∀ v, N v ≤ ‖v‖ ^ 2

section Inversion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : V → ℝ}

theorem IsGauge.pos (hN : IsGauge N) {v : V} (hv : v ≠ 0) : 0 < N v :=
  lt_of_lt_of_le (by have := norm_pos_iff.2 hv; positivity) (hN.le v)

open Classical in
/-- The map `v ↦ v / N v`. -/
def inversionMap (N : V → ℝ) (x : OnePoint V) : OnePoint V :=
  x.elim ((0 : V) : OnePoint V) fun v =>
    if v = 0 then ∞ else (((N v)⁻¹ • v : V) : OnePoint V)

theorem inversionMap_infty : inversionMap N ∞ = ((0 : V) : OnePoint V) :=
  rfl

theorem inversionMap_zero : inversionMap N ((0 : V) : OnePoint V) = ∞ :=
  if_pos rfl

theorem inversionMap_coe {v : V} (hv : v ≠ 0) :
    inversionMap N (v : OnePoint V) = (((N v)⁻¹ • v : V) : OnePoint V) :=
  if_neg hv

theorem inversionMap_inversionMap (hN : IsGauge N) (x : OnePoint V) :
    inversionMap N (inversionMap N x) = x := by
  induction x with
  | infty => rw [inversionMap_infty, inversionMap_zero]
  | coe v =>
    by_cases hv : v = 0
    · rw [hv, inversionMap_zero, inversionMap_infty]
    · have h0 := hN.pos hv
      have h1 : (N v)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero h0.ne') hv
      rw [inversionMap_coe hv, inversionMap_coe h1, hN.map_smul, smul_smul]
      congr 1
      have : ((N v)⁻¹ ^ 2 * N v)⁻¹ * (N v)⁻¹ = 1 := by field_simp
      rw [this, one_smul]

theorem continuous_inversionMap [ProperSpace V] (hN : IsGauge N) :
    Continuous (inversionMap N) := by
  have hnorm : ∀ v : V, v ≠ 0 → ‖v‖⁻¹ ≤ ‖(N v)⁻¹ • v‖ ∧ ‖(N v)⁻¹ • v‖ ≤ 2 * ‖v‖⁻¹ := by
    intro v hv
    have h0 := hN.pos hv
    have h1 := norm_pos_iff.2 hv
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_eq_div]
    constructor
    · rw [inv_eq_one_div, div_le_div_iff₀ h1 h0]
      linarith [hN.ge v, sq ‖v‖]
    · rw [← div_eq_mul_inv, div_le_div_iff₀ h0 h1]
      linarith [hN.le v, sq ‖v‖]
  rw [continuous_iff_continuousAt]
  intro x
  induction x with
  | infty =>
    rw [OnePoint.continuousAt_infty', inversionMap_infty, coclosedCompact_eq_cocompact,
      Metric.cobounded_eq_cocompact.symm]
    have h1 : Tendsto (fun v : V => (N v)⁻¹ • v) (Bornology.cobounded V) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h2 : Tendsto (fun v : V => 2 * ‖v‖⁻¹) (Bornology.cobounded V) (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop).const_mul (2 : ℝ)
      refine squeeze_zero' (.of_forall fun v => norm_nonneg _) ?_ h2
      filter_upwards [(Bornology.eventually_ne_cobounded (0 : V))] with v hv using (hnorm v hv).2
    refine ((continuous_coe.tendsto (0 : V)).comp h1).congr' ?_
    filter_upwards [(Bornology.eventually_ne_cobounded (0 : V))] with v hv
    exact (inversionMap_coe hv).symm
  | coe v =>
    rw [OnePoint.continuousAt_coe]
    by_cases hv : v = 0
    · subst hv
      rw [ContinuousAt, ← nhdsNE_sup_pure (0 : V)]
      refine Tendsto.sup ?_ (tendsto_pure_nhds _ _)
      have h1 : Tendsto (fun w : V => (N w)⁻¹ • w) (𝓝[≠] 0) (Bornology.cobounded V) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono' _ ?_ (tendsto_norm_nhdsNE_zero.inv_tendsto_nhdsGT_zero)
        filter_upwards [self_mem_nhdsWithin] with w hw using (hnorm w hw).1
      have h2 : Tendsto (fun w : V => (((N w)⁻¹ • w : V) : OnePoint V)) (𝓝[≠] 0) (𝓝 ∞) := by
        refine (OnePoint.tendsto_coe_infty.mono_left ?_).comp h1
        rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]
      rw [Function.comp_apply, inversionMap_zero]
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (inversionMap_coe hw).symm
    · have h1 : ContinuousAt (fun w : V => (((N w)⁻¹ • w : V) : OnePoint V)) v :=
        continuous_coe.continuousAt.comp
          ((hN.continuous.continuousAt.inv₀ (hN.pos hv).ne').smul continuousAt_id)
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hv] with w hw
      exact (inversionMap_coe hw).symm

/-- **The inversion along the rays** with `v ↦ v / N v`. -/
def inversion [ProperSpace V] (hN : IsGauge N) : OnePoint V ≃ₜ OnePoint V where
  toFun := inversionMap N
  invFun := inversionMap N
  left_inv := inversionMap_inversionMap hN
  right_inv := inversionMap_inversionMap hN
  continuous_toFun := continuous_inversionMap hN
  continuous_invFun := continuous_inversionMap hN

end Inversion

/-- A homeomorphism of the one-point compactification that fixes infinity is one of the space. -/
theorem exists_homeomorph_of_infty {X : Type*} [TopologicalSpace X] (h : OnePoint X ≃ₜ OnePoint X)
    (h0 : h ∞ = ∞) : ∃ s : X ≃ₜ X, ∀ x : X, h x = s x := by
  have key : ∀ g : OnePoint X ≃ₜ OnePoint X, g ∞ = ∞ → ∃ s : X → X, Continuous s ∧
      ∀ x : X, g x = s x := by
    intro g hg
    have hne : ∀ x : X, g x ≠ ∞ := fun x hx =>
      OnePoint.coe_ne_infty x (g.injective (hx.trans hg.symm))
    choose s hs using fun x => OnePoint.ne_infty_iff_exists.1 (hne x)
    refine ⟨s, ?_, fun x => (hs x).symm⟩
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff]
    exact (g.continuous.comp continuous_coe).congr fun x => (hs x).symm
  obtain ⟨s, hs, hsx⟩ := key h h0
  obtain ⟨r, hr, hrx⟩ := key h.symm (h.symm_apply_eq.2 h0.symm)
  refine ⟨⟨⟨s, r, fun x => ?_, fun x => ?_⟩, hs, hr⟩, hsx⟩
  · apply OnePoint.coe_injective
    rw [← hrx, ← hsx, h.symm_apply_apply]
  · apply OnePoint.coe_injective
    rw [← hsx, ← hrx, h.apply_symm_apply]

end FurtherProofs.DiscPair

end
