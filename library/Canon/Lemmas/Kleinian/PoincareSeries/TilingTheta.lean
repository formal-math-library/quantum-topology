/-
The coset series over a tiling is holomorphic, also at fixed points.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.CosetTheta

/-!
# The coset series over a tiling

Near each point only finitely many translates of a small disc meet it, so the integral over the
disc of a density invariant under the group is at most that number times the integral over the
fundamental set.  Applied to the sum of the moduli of the translates of a form this bounds them
near each point by a summable family, whether the group acts freely there or not: so the series
converges absolutely everywhere and is holomorphic.

## Main results

* `Kleinian.PoincareSeries.IsTiling.exists_lintegral_closedBall_le`: invariant densities on small
  discs.
* `Kleinian.PoincareSeries.AutomorphicData.exists_summable_bound_of_tiling`: the local bound.
* `Kleinian.PoincareSeries.AutomorphicData.differentiableOn_theta_of_tiling`: the series is
  holomorphic.
* `Kleinian.PoincareSeries.AutomorphicData.cosetTheta_add`: it is additive in the form.
-/

open MeasureTheory Metric Set Filter Topology Function
open scoped ENNReal Real

noncomputable section

namespace Kleinian.PoincareSeries

variable {G : Type*} [Group G] [Countable G] {T : G → ℂ → ℂ} {U F : Set ℂ}

/-- **Invariant densities on small discs.**  About each point there is a disc on which every
invariant density has integral at most a multiple of that over the fundamental set. -/
theorem IsTiling.exists_lintegral_closedBall_le (h : IsTiling T U F) {c : ℂ} (hc : c ∈ U) :
    ∃ R > 0, closedBall c R ⊆ U ∧ ∃ N : ℕ, ∀ f : ℂ → ℝ≥0∞,
      AEMeasurable f (volume.restrict F) →
      (∀ a, ∀ z ∈ U, ENNReal.ofReal (Complex.normSq (deriv (T a) z)) * f (T a z) = f z) →
      ∫⁻ z in closedBall c R, f z ≤ N * ∫⁻ z in F, f z := by
  classical
  obtain ⟨W, hW, hfin⟩ := h.exists_finite c hc
  obtain ⟨R, hR, hsub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hW (h.isOpen.mem_nhds hc))
  refine ⟨R, hR, fun z hz => (hsub hz).2, hfin.toFinset.card, fun f hfm hf => ?_⟩
  set B := closedBall c R
  have hB : MeasurableSet B := isClosed_closedBall.measurableSet
  have hBU : B ⊆ U := fun z hz => (hsub hz).2
  have hS : ∀ a, MeasurableSet (F ∩ T a ⁻¹' B) := fun a => by
    rw [show F ∩ T a ⁻¹' B = F ∩ T a⁻¹ '' B from ?_]
    · exact h.measurableSet.inter (h.measurableSet_image _ hB hBU)
    ext z
    refine ⟨fun hz => ⟨hz.1, T a z, hz.2, h.map_inv a (h.subset hz.1)⟩, ?_⟩
    rintro ⟨hz, w, hw, rfl⟩
    refine ⟨hz, ?_⟩
    show T a (T a⁻¹ w) ∈ B
    rwa [← h.map_mul _ _ w (hBU hw), mul_inv_cancel, h.map_one w (hBU hw)]
  -- the disc is covered by its parts in the translates
  have hle : ∫⁻ z in B, f z ≤ ∑' a, ∫⁻ z in T a '' (F ∩ T a ⁻¹' B), f z := by
    refine le_trans (lintegral_mono' (Measure.restrict_mono_ae ?_) le_rfl) (lintegral_iUnion_le _ f)
    filter_upwards [h.cover] with z hz hzB
    obtain ⟨a, w, hw, rfl⟩ := mem_iUnion.1 (hz (hBU hzB))
    exact mem_iUnion.2 ⟨a, w, ⟨hw, hzB⟩, rfl⟩
  refine hle.trans (le_of_eq_of_le (tsum_congr fun a => ?_)
    (le_of_eq_of_le (lintegral_tsum fun a => (hfm.indicator (hS a))).symm ?_))
  · rw [h.isHolomorphicAction.setLIntegral_image a (hS a) (inter_subset_left.trans h.subset)]
    rw [setLIntegral_congr_fun (hS a) fun z hz => hf a z (h.subset hz.1),
      setLIntegral_indicator (hS a), inter_eq_left.2 inter_subset_left]
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine setLIntegral_mono' h.measurableSet fun z hz => ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_left (Nat.cast_le.2 ?_) _
  rcases (s.filter fun a => z ∈ F ∩ T a ⁻¹' B).eq_empty_or_nonempty with he | ⟨a₀, ha₀⟩
  · rw [he, Finset.card_empty]; exact Nat.zero_le _
  refine Finset.card_le_card_of_injOn (fun a => a * a₀⁻¹) (fun a ha => ?_)
    fun a _ b _ hab => mul_right_cancel hab
  have hz₀ : T a₀ z ∈ B := (Finset.mem_filter.1 ha₀).2.2
  have hza : T a z ∈ B := (Finset.mem_filter.1 ha).2.2
  rw [SetLike.mem_coe, Set.Finite.mem_toFinset]
  refine ⟨T a z, ⟨T a₀ z, hsub hz₀, ?_⟩, (hsub hza).1⟩
  rw [← h.map_mul _ _ z (h.subset hz), inv_mul_cancel_right]

namespace AutomorphicData

variable {ι : Type*} [Countable ι] {H : Subgroup G} {s : ι → G} {D : Set ℂ} {φ ψ : ℂ → ℂ}

/-- **The local bound.**  Near each point the translates of a holomorphic form by representatives
of the cosets are bounded by a summable family. -/
theorem exists_summable_bound_of_tiling (hd : AutomorphicData T U H s D φ) (h : IsTiling T U F)
    (hφ : DifferentiableOn ℂ φ U) {c : ℂ} (hc : c ∈ U) :
    ∃ r > 0, ball c r ⊆ U ∧ ∃ u : ι → ℝ, Summable u ∧
      ∀ i, ∀ z ∈ ball c r, ‖pullback (T (s i)) φ z‖ ≤ u i := by
  obtain ⟨R, hR, hsub, N, hN⟩ := h.exists_lintegral_closedBall_le hc
  set term : ι → ℂ → ℂ := fun i => pullback (T (s i)) φ
  have hterm : ∀ i, DifferentiableOn ℂ (term i) U := fun i => h.differentiableOn_pullback hφ _
  have hmeas : ∀ i, ∀ S ⊆ U, MeasurableSet S →
      AEMeasurable (fun z => ‖term i z‖ₑ) (volume.restrict S) := fun i S hS hSm =>
    (((hterm i).continuousOn.mono hS).aestronglyMeasurable hSm).enorm
  set B := ball c R
  have hBU : B ⊆ U := ball_subset_closedBall.trans hsub
  have hbound : ∑' i, ∫⁻ z in B, ‖term i z‖ₑ ≠ ⊤ := by
    rw [← lintegral_tsum fun i => hmeas i _ hBU measurableSet_ball]
    refine ne_top_of_le_ne_top ?_ ((lintegral_mono_set ball_subset_closedBall).trans
      (hN _ (.tsum fun i => hmeas i _ h.subset h.measurableSet) fun a z hz => ?_))
    · rw [lintegral_tsum fun i => hmeas i _ h.subset h.measurableSet]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (hd.tsum_lintegral_term_lt_top h.measurableSet h.subset h.isWandering).ne
    · obtain ⟨σ, hσ⟩ := hd.exists_carries a
      rw [← ENNReal.tsum_mul_left, ← σ.tsum_eq fun i => ‖term i z‖ₑ]
      exact tsum_congr fun i => by rw [← enorm_pullback, hσ i z hz]
  refine ⟨R / 2, half_pos hR, (ball_subset_ball (by linarith)).trans hBU,
    fun i => (π * (R / 2) ^ 2)⁻¹ * (∫⁻ z in B, ‖term i z‖ₑ).toReal,
    (ENNReal.summable_toReal hbound).mul_left _, fun i z hz => ?_⟩
  have hz2 : closedBall z (R / 2) ⊆ closedBall c R :=
    closedBall_subset_closedBall' (by linarith [mem_ball.1 hz])
  show ‖term i z‖ ≤ (π * (R / 2) ^ 2)⁻¹ * _
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
  refine (mul_norm_le_setIntegral_norm ((hterm i).mono (hz2.trans hsub)) (half_pos hR)).trans
    ((setIntegral_mono_set ((((hterm i).continuousOn.mono hsub).norm.integrableOn_compact
      (isCompact_closedBall c R)).mono_set ball_subset_closedBall)
      (ae_of_all _ fun w => norm_nonneg _)
      (ball_subset_ball' (by linarith [mem_ball.1 hz])).eventuallyLE).trans (le_of_eq ?_))
  rw [integral_norm_eq_lintegral_enorm
    (((hterm i).continuousOn.mono hBU).aestronglyMeasurable measurableSet_ball)]

/-- The series converges absolutely at each point. -/
theorem summable_of_tiling (hd : AutomorphicData T U H s D φ) (h : IsTiling T U F)
    (hφ : DifferentiableOn ℂ φ U) {z : ℂ} (hz : z ∈ U) :
    Summable fun i => pullback (T (s i)) φ z := by
  obtain ⟨r, hr, -, u, hu, hle⟩ := hd.exists_summable_bound_of_tiling h hφ hz
  exact .of_norm_bounded hu fun i => hle i z (mem_ball_self hr)

/-- **The series over a tiling is holomorphic.** -/
theorem differentiableOn_theta_of_tiling (hd : AutomorphicData T U H s D φ) (h : IsTiling T U F)
    (hφ : DifferentiableOn ℂ φ U) : DifferentiableOn ℂ (cosetTheta T s φ) U := fun c hc => by
  obtain ⟨r, hr, hsub, u, hu, hle⟩ := hd.exists_summable_bound_of_tiling h hφ hc
  exact ((Complex.differentiableOn_tsum_of_summable_norm hu
    (fun i => (h.differentiableOn_pullback hφ (s i)).mono hsub) isOpen_ball
      hle).differentiableAt (ball_mem_nhds c hr)).differentiableWithinAt

/-- The series is additive in the form. -/
theorem cosetTheta_add (hd : AutomorphicData T U H s D φ) (hd' : AutomorphicData T U H s D ψ)
    (h : IsTiling T U F) (hφ : DifferentiableOn ℂ φ U) (hψ : DifferentiableOn ℂ ψ U) {z : ℂ}
    (hz : z ∈ U) : cosetTheta T s (φ + ψ) z = cosetTheta T s φ z + cosetTheta T s ψ z := by
  rw [cosetTheta, cosetTheta, cosetTheta,
    ← Summable.tsum_add (hd.summable_of_tiling h hφ hz) (hd'.summable_of_tiling h hψ hz)]
  exact tsum_congr fun i => by simp [pullback, add_mul]

end AutomorphicData

end Kleinian.PoincareSeries
