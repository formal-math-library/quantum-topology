/-
Monopoles on the necks of a four-manifold are trajectories on the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.Limits.LiftedFlow
import Canon.Lemmas.MonopoleFloer.TameMultiple
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.WeightedContinuation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Solutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckFlow

/-!
# Monopoles on necks as trajectories on the blow-up

On a neck a solution of the Seiberg-Witten equations is a flow line, up to gauge transformations.
If its spinor is not zero at one time, then it is zero at no time, and the flow line is covered by a
trajectory on the blow-up.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.SolvesOn.exists_isTrajectoryOn`: **the
  trajectory.**
-/

open scoped Manifold ContDiff Topology
open Set Filter MonopoleFloer
open SeibergWitten (contMDiff_direction direction_sq_add_sq_add_sq norm_spinorSMul)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {N : S.Neck} {c : N.datum.Slice → Fin 3 → ℝ}
  (hc : IsTame N.datum.isLocalFrameOn N.datum.field fun _ => (c, 0))
include hc

/-- **Solutions on a neck** whose spinor is not zero at one time are trajectories on the blow-up, up
to gauge transformations. -/
theorem SpincBundle.Neck.SolvesOn.exists_isTrajectoryOn
    {q : MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
    (hq : IsTame N.datum.isLocalFrameOn N.datum.field q) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) {a b δ : ℝ} (hδ : 0 < δ) (hN : Icc (a - δ) (b + δ) ⊆ N.times)
    {v : M → PairSpace} (hv : S.pairs.IsSmooth v)
    (h : N.SolvesOn (fun t => (fun _ => (c, 0)) + β t • q) (Icc (a - δ) (b + δ)) v) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (h0 : (N.slice v t₀).2 ≠ 0) :
    ∃ γ : ℝ → BlownUp N.datum.Slice, IsTrajectoryOn N.datum.isLocalFrameOn N.datum.field
        (fun t => (fun _ => (c, 0)) + β t • q) (Icc a b) γ ∧
      ∀ t ∈ Icc a b, (N.slice v t).2 ≠ 0 ∧ ∃ g ∈ gaugeGroup N.datum.Slice,
        γ t = (blowUp N.datum.frame (N.slice v t)).gauge N.datum.isLocalFrameOn N.datum.field
          g := by
  have he := N.datum.isLocalFrameOn
  have hu := N.datum.contMDiff_field
  have hu0 := N.datum.field_ne_zero
  have hn := contMDiff_direction he N.datum.field hu hu0
  let p (t : ℝ) : MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice :=
    (fun _ => (c, 0)) + β t • q
  have hp (t : ℝ) : IsTame he N.datum.field (p t) := isTame_add hu hu0 hc (hq.smul (β t))
  obtain ⟨θ, z, hθ, ⟨hz, hzf⟩, h1⟩ := N.exists_isFlowOn hv (half_pos hδ)
    (J := Icc (a - δ / 2) (b + δ / 2))
    (fun t ht => (Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2])).trans hN)
    (fun t g hg x hx => apply_gaugeField_of_isTame (hp t) hu0 hn hg hx)
    (h.mono (Icc_subset_Icc (by linarith) (by linarith)))
  have ht {t : ℝ} (ht : t ∈ Icc (a - δ / 2) (b + δ / 2)) : ∃ g ∈ gaugeGroup N.datum.Slice,
      N.slice v t = gaugeField N.datum.isLocalFrameOn N.datum.field g (z t) :=
    ⟨_, phaseTurn_mem_gaugeGroup hθ (const_mem_gaugeGroup norm_one) t, (h1 t ht).2.symm⟩
  have hz0 {t : ℝ} (ht' : t ∈ Icc (a - δ / 2) (b + δ / 2)) : (N.slice v t).2 = 0 ↔ (z t).2 = 0 := by
    obtain ⟨g, hg, h2⟩ := ht ht'
    rw [h2, funext_iff, funext_iff]
    refine forall_congr' fun y => ?_
    simp only [Pi.zero_apply]
    rw [← norm_eq_zero, ← norm_eq_zero (a := (z t).2 y)]
    exact Eq.congr_left (norm_spinorSMul
      (direction_sq_add_sq_add_sq he N.datum.field (hu0 y)) (hg.2 y) _)
  have h2 {t : ℝ} (ht : t ∈ Ioo (a - δ / 2) (b + δ / 2)) : (z t).2 ≠ 0 := fun h3 => h0 <| by
    have h4 : t₀ ∈ Ioo (a - δ / 2) (b + δ / 2) := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    refine (hz0 (Ioo_subset_Icc_self h4)).2 (spinor_eq_zero_of_weighted_flow he hu hu0 hq
      hβ.continuous ordConnected_Ioo isOpen_Ioo hz (fun t ht => ?_) ht h3 h4)
    rw [hzf t (Ioo_subset_Icc_self ht)]
    simp [MonopoleFloer.gradient, p]
  -- the path at all times
  let χ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2 + δ / 8, (b - a) / 2 + δ / 4,
    by linarith [ht₀.1.trans ht₀.2], by linarith⟩
  let ρ (t : ℝ) : ℝ := (a + b) / 2 + χ t * (t - (a + b) / 2)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const))
  have hρ1 {t : ℝ} (ht : t ∈ Icc a b) : ∀ᶠ s in 𝓝 t, ρ s = s := by
    have h3 : t ∈ Metric.ball ((a + b) / 2) χ.rIn := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> simp only [χ] <;> linarith [ht.1, ht.2]
    filter_upwards [χ.eventuallyEq_one_of_mem_ball h3] with s hs
    simp only [ρ, hs, Pi.one_apply, one_mul, add_sub_cancel]
  have hρ2 (t : ℝ) : ρ t ∈ Ioo (a - δ / 2) (b + δ / 2) := by
    have h3 : |χ t * (t - (a + b) / 2)| < (b - a) / 2 + δ / 2 := by
      by_cases h4 : t ∈ Metric.ball ((a + b) / 2) χ.rOut
      · rw [Metric.mem_ball, Real.dist_eq] at h4
        rw [abs_mul, abs_of_nonneg χ.nonneg]
        refine (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans_lt (h4.trans ?_)
        simp only [χ]
        linarith
      · rw [← χ.support_eq, Function.notMem_support] at h4
        rw [h4, zero_mul, abs_zero]
        linarith [ht₀.1.trans ht₀.2]
    rw [abs_lt] at h3
    constructor <;> simp only [ρ] <;> linarith [h3.1, h3.2]
  refine ⟨fun t => blowUp N.datum.frame (z (ρ t)), isTrajectoryOn_blowUp he hn hp
    (isSmoothFamily_comp hz hρ) (fun t ht => ?_) fun t => h2 (hρ2 t), fun t ht' => ?_⟩
  · have h3 : timeDeriv 1 (fun s => z (ρ s)) t = timeDeriv 1 z t := by
      rw [timeDeriv_one, timeDeriv_one]
      refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
      · exact EventuallyEq.deriv_eq ((hρ1 ht).mono fun s hs => by simp only [hs])
      · exact EventuallyEq.deriv_eq ((hρ1 ht).mono fun s hs => by simp only [hs])
    rw [h3, (hρ1 ht).self_of_nhds]
    exact hzf t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have h3 : t ∈ Ioo (a - δ / 2) (b + δ / 2) := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    refine ⟨fun h4 => h2 h3 ((hz0 (Ioo_subset_Icc_self h3)).1 h4), ?_⟩
    obtain ⟨g, hg, h4⟩ := ht (Ioo_subset_Icc_self h3)
    refine ⟨_, inv_mem_gaugeGroup hg, ?_⟩
    rw [h4, blowUp_gaugeField hu0 hg, gauge_inv_gauge hu0 hg]
    exact congrArg (fun s => blowUp N.datum.frame (z s)) (hρ1 ht').self_of_nhds

end FurtherProofs.MonopoleKnot
