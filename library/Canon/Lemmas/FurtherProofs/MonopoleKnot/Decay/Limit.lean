/-
Smooth limits of monopole fields at an end of the time axis.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFieldLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Displacement
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Solvable
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Limits of paths that come to rest

A sequence of smooth pairs which is Cauchy in all Sobolev norms has a smooth limit.  So a path of
pairs whose velocity decays exponentially in all these norms tends to a smooth pair, at the same
rate.

## Main results

* `FurtherProofs.MonopoleKnot.exists_tendsto_of_cauchy`: smooth limits of Cauchy sequences.
* `FurtherProofs.MonopoleKnot.exists_fieldNorm_sub_le_exp`: the limit of a path.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MonopoleFloer Filter
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- **The way of a path** whose speed decays exponentially. -/
theorem fieldNorm_sub_le_exp {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {k : ℕ}
    {δ C s t : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hst : s ≤ t) (h : ∀ r ∈ Icc s t,
      fieldNorm e k (timeDeriv 1 z r) ≤ C * Real.exp (-δ * r)) :
    fieldNorm e k (z t - z s) ≤ C / δ * Real.exp (-δ * s) := by
  have h1 := continuous_fieldNorm_family he (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) k
  refine (fieldNorm_sub_le_integral_timeDeriv he k hz hst).trans
    ((intervalIntegral.integral_mono_on hst (h1.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) h).trans ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _
    (neg_ne_zero.2 hδ.ne'), integral_exp, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [inv_mul_eq_div, ← neg_sub, neg_div_neg_eq]
  gcongr
  exact sub_le_self _ (Real.exp_pos (-δ * t)).le

variable [T2Space Y]

/-- **Smooth limits**: a sequence which is Cauchy in all Sobolev norms has a smooth limit. -/
theorem exists_tendsto_of_cauchy {z : ℕ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothField (z n))
    (h : ∀ k, ∀ ε > 0, ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j → fieldNorm e k (z i - z j) < ε) :
    ∃ x, IsSmoothField x ∧ ∀ k, Tendsto (fun n => fieldNorm e k (z n - x)) atTop (𝓝 0) := by
  have h0 : ∀ k x, 0 ≤ fieldNorm e k x := fun k x => Real.sqrt_nonneg _
  let s (n : ℕ) : FrameFields he SpinorPair :=
    .mk he (extendedSection (0, z n)) (contMDiff_extendedSection ⟨contMDiff_const, hz n⟩)
  have hs : ∀ i j, ⇑(s i) - ⇑(s j) = extendedSection (0, z i - z j) := fun i j => by
    rw [FrameFields.coe_mk, FrameFields.coe_mk, ← map_sub, Prod.mk_sub_mk, sub_zero]
  have hc : ∀ m, ∀ ε > 0, ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j → jetNorm e m (⇑(s i) - ⇑(s j)) < ε := by
    intro m ε hε
    obtain ⟨C, hC⟩ := exists_jetNorm_extendedSection_le he m
    obtain ⟨N, hN⟩ := h m (ε / (|C| + 1)) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [hs]
    have h1 := hC (z i - z j) ⟨(hz i).1.sub (hz j).1, (hz i).2.sub (hz j).2⟩
    have h2 := (lt_div_iff₀ (by positivity)).1 (hN i hi j hj)
    nlinarith [le_abs_self C, h0 m (z i - z j)]
  obtain ⟨v, hv, hlim⟩ := exists_contMDiff_tendsto_of_cauchy he (fun n => (s n).contMDiff) hc
  have ht : Tendsto s atTop (𝓝 (.mk he v hv)) := tendsto_iff_norm_sub_tendsto_zero.2
    (hlim.congr fun n => by rw [FrameFields.norm_eq]; rfl)
  refine ⟨(extendedSection.symm v).2, (isSmoothExtended_symm hv).2, fun k => ?_⟩
  obtain ⟨C, hC⟩ := exists_fieldNorm_symm_le he k
  refine squeeze_zero (fun n => h0 k _) (fun n => ?_)
    (by simpa using (tendsto_jetNorm_sub_of_cauchy hc ht k).const_mul C)
  have h1 := hC (⇑(s n) - v) ((s n).contMDiff.sub hv)
  rw [map_sub, FrameFields.coe_mk, LinearEquiv.symm_apply_apply] at h1
  exact h1

/-- **The limit of a path** whose velocity decays exponentially in all Sobolev norms. -/
theorem exists_fieldNorm_sub_le_exp {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ k, ∃ C T : ℝ, ∀ t ≥ T,
      fieldNorm e k (timeDeriv 1 z t) ≤ C * Real.exp (-δ * t)) :
    ∃ x, IsSmoothField x ∧ TendsToField e atTop z x ∧ ∀ k, ∃ C T : ℝ, ∀ t ≥ T,
      fieldNorm e k (z t - x) ≤ C * Real.exp (-δ * t) := by
  have hz' := fun t => isSmoothField_slice hz t
  have h0 : ∀ k x, 0 ≤ fieldNorm e k x := fun k x => Real.sqrt_nonneg _
  have h1 : ∀ k, ∃ C T : ℝ, ∀ s ≥ T, ∀ t ≥ s,
      fieldNorm e k (z t - z s) ≤ C * Real.exp (-δ * s) := fun k => by
    obtain ⟨C, T, hC⟩ := h k
    refine ⟨|C| / δ, T, fun s hs t ht => fieldNorm_sub_le_exp he hz hδ (abs_nonneg C) ht
      fun r hr => (hC r (hs.le.trans hr.1)).trans ?_⟩
    gcongr
    exact le_abs_self C
  have hexp : ∀ C : ℝ, Tendsto (fun t => C * Real.exp (-δ * t)) atTop (𝓝 0) := fun C => by
    have h2 := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
    rwa [mul_zero] at h2
  obtain ⟨x, hx, hlim⟩ := exists_tendsto_of_cauchy he (fun n : ℕ => hz' n) fun k ε hε => by
    obtain ⟨C, T, hC⟩ := h1 k
    obtain ⟨N, hN⟩ := eventually_atTop.1 (((hexp C).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds hε) |>.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop T))
    have h3 : ∀ i ≥ N, ∀ j ≥ i, fieldNorm e k (z j - z i) < ε := fun i hi j hj =>
      (hC i (hN i hi).2 j (Nat.cast_le.2 hj)).trans_lt (hN i hi).1
    refine ⟨N, fun i hi j hj => ?_⟩
    rcases le_total i j with hij | hij
    · rw [fieldNorm_sub_comm he (hz' _) (hz' _)]
      exact h3 i hi j hij
    · exact h3 j hj i hij
  have h2 : ∀ k, ∃ C T : ℝ, ∀ t ≥ T, fieldNorm e k (z t - x) ≤ C * Real.exp (-δ * t) := fun k => by
    obtain ⟨C, T, hC⟩ := h1 k
    refine ⟨C, T, fun t ht => ge_of_tendsto
      (by simpa only [add_zero] using (hlim k).const_add (C * _)) ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop t] with n hn
    refine (fieldNorm_sub_le he (hz' t) (hz' n) hx k).trans (add_le_add_left ?_ _)
    rw [fieldNorm_sub_comm he (hz' _) (hz' _)]
    exact hC t ht n hn
  refine ⟨x, hx, (tendsToField_iff he hz' hx).2 fun k => ?_, h2⟩
  obtain ⟨C, T, hC⟩ := h2 k
  exact squeeze_zero' (.of_forall fun t => h0 k _) ((eventually_ge_atTop T).mono hC) (hexp C)

end FurtherProofs.MonopoleKnot
