/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.SplittingFamily
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Continuous eigenvectors of a family of splittings

The representations of a continuous family of splittings are those of the torus of the
coordinates, so the average over the torus projects onto the fixed vectors, continuously in the
parameter.  Near every parameter the family has an eigenvector of one weight that varies
continuously.

## Main results

* `KTheory.CompactOperatorBundle.IsContinuousFamily.exists_eigenvector`: the eigenvector.
-/

open Filter LieStrata MeasureTheory Set
open scoped Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {ι G X P H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G} {W : Type*} [TopologicalSpace W]
  {S : W → τ.TorusSplitting a}

/-- A vector fixed by one member of a family continues to fixed vectors of the nearby ones. -/
theorem IsContinuousFamily.exists_fixed_vector (hS : IsContinuousFamily S) {w₀ : W} {e : H}
    (he : ‖e‖ = 1) (hfix : ∀ y, ((S w₀).rep y : H →L[ℂ] H) e = e) :
    ∃ N ∈ 𝓝 w₀, ∃ v : W → H, ContinuousOn v N ∧ ∀ w ∈ N, ‖v w‖ = 1 ∧
      ∀ y, ((S w).rep y : H →L[ℂ] H) (v w) = v w := by
  let q : (ι → ℝ) → (ι → UnitAddCircle) := Pi.map fun _ => ((↑) : ℝ → UnitAddCircle)
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  have hrep : ∀ w y y', q y = q y' → (S w).rep y = (S w).rep y' := fun w y y' h => by
    have hm : ∀ i, ∃ k : ℤ, y' i = y i + k := fun i => by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 (congrFun h i))
      exact ⟨k, by rw [zsmul_one] at hk; rw [hk, add_neg_cancel_left]⟩
    choose k hk using hm
    rw [show y' = y + fun i => (k i : ℝ) from funext hk, (S w).rep_add, (S w).rep_int, mul_one]
  let s : (ι → UnitAddCircle) → (ι → ℝ) := Function.surjInv hq.surjective
  have hs : ∀ w y, (S w).rep (s (q y)) = (S w).rep y := fun w y =>
    hrep w _ _ (Function.surjInv_eq hq.surjective _)
  have hmul : ∀ w θ θ', (S w).rep (s (θ + θ')) = (S w).rep (s θ) * (S w).rep (s θ') :=
    fun w θ θ' => by
      obtain ⟨y, rfl⟩ := hq.surjective θ
      obtain ⟨y', rfl⟩ := hq.surjective θ'
      rw [show q y + q y' = q (y + y') from rfl, hs, hs, hs, (S w).rep_add]
  let F : W → (ι → UnitAddCircle) → H := fun w θ => ((S w).rep (s θ) : H →L[ℂ] H) e
  have hF : Continuous fun p : W × (ι → UnitAddCircle) => F p.1 p.2 :=
    (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.1
      ((hS.continuous_rep e).congr fun p => by
        show ((S p.1).rep p.2 : H →L[ℂ] H) e = ((S p.1).rep (s (q p.2)) : H →L[ℂ] H) e
        rw [hs])
  let μ : Measure (ι → UnitAddCircle) := Measure.pi fun _ => AddCircle.haarAddCircle
  have hint : ∀ w, Integrable (F w) μ := fun w =>
    (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let x : W → H := fun w => ∫ θ, F w θ ∂μ
  have hx : Continuous x := by
    refine continuous_iff_continuousAt.2 fun w => Metric.tendsto_nhds.2 fun ε hε => ?_
    have hev : ∀ᶠ w' in 𝓝 w, ∀ θ ∈ (univ : Set (ι → UnitAddCircle)),
        ‖F w' θ - F w θ‖ < ε / 2 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun θ _ => ?_
      have hc : Continuous fun p : W × (ι → UnitAddCircle) => ‖F p.1 p.2 - F w p.2‖ :=
        (hF.sub (hF.comp (continuous_const.prodMk continuous_snd))).norm
      exact (hc.tendsto (w, θ)).eventually_lt_const (by simpa using half_pos hε)
    filter_upwards [hev] with w' hw'
    rw [dist_eq_norm, ← integral_sub (hint w') (hint w)]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    simpa using norm_integral_le_of_norm_le_const
      (μ := μ)
      (Eventually.of_forall fun θ => (hw' θ (mem_univ θ)).le)
  have hinv : ∀ w y, ((S w).rep y : H →L[ℂ] H) (x w) = x w := fun w y => by
    refine (ContinuousLinearMap.integral_comp_comm _ (hint w)).symm.trans ?_
    refine Eq.trans ?_ (integral_add_left_eq_self (F w) (q y))
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    show _ = ((S w).rep (s (q y + θ)) : H →L[ℂ] H) e
    rw [hmul, hs, Submonoid.coe_mul, mul_apply_eq_comp]
  have hx₀ : x w₀ = e := by
    show ∫ θ, ((S w₀).rep (s θ) : H →L[ℂ] H) e ∂μ = e
    simp [hfix]
  have hne : x w₀ ≠ 0 := fun h => by
    rw [hx₀] at h
    simp [h] at he
  refine ⟨{w | x w ≠ 0}, (hx.isOpen_preimage _ isOpen_ne).mem_nhds hne,
    fun w => ((‖x w‖⁻¹ : ℝ) : ℂ) • x w, ?_, fun w hw => ⟨?_, fun y => ?_⟩⟩
  · exact (Complex.continuous_ofReal.comp_continuousOn (hx.norm.continuousOn.inv₀ fun w hw =>
      norm_ne_zero_iff.2 hw)).smul hx.continuousOn
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  · rw [map_smul, hinv]

/-- **A continuous eigenvector of one weight** near a member of a family. -/
theorem IsContinuousFamily.exists_eigenvector (hS : IsContinuousFamily S) (w₀ : W) :
    ∃ N ∈ 𝓝 w₀, ∃ (ν : ι → ℤ) (v : W → H), ContinuousOn v N ∧ ∀ w ∈ N, ‖v w‖ = 1 ∧
      ∀ y, ((S w).rep y : H →L[ℂ] H) (v w) = (weightExp ν y : ℂ) • v w := by
  obtain ⟨ν, e, he, hfix⟩ := (S w₀).exists_shift_fix
  obtain ⟨N, hN, v, hv, hvN⟩ := (hS.shift ν).exists_fixed_vector he hfix
  refine ⟨N, hN, ν, v, hv, fun w hw => ⟨(hvN w hw).1, fun y => ?_⟩⟩
  have h := (hvN w hw).2 y
  rw [TorusSplitting.shift_rep, Submonoid.coe_mul, mul_apply_eq_comp, coe_weightUnitary,
    FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self] at h
  conv_rhs => rw [← h]
  rw [smul_smul, ← Circle.coe_mul, ← weightExp_add_weight, add_neg_cancel, weightExp_zero,
    Circle.coe_one, one_smul]

end KTheory.CompactOperatorBundle
