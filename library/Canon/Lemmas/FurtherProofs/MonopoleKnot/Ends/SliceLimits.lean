/-
Values and rates of the slices on an end of a four-manifold tend to those of the limit.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.RateLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Points
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.WeightedEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckFlow

/-!
# Values and rates far out on an end

Far out on an end of a four-manifold the slices of a pair with a limit are a smooth path which tends
to the limit.  So the values of the functional and the rates tend to those of the limit, for all
tame perturbations.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsAsymptotic.exists_tendsToField`: the slices as a
  path.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsAsymptotic.tendsto_perturbedValue`,
  `FurtherProofs.MonopoleKnot.SpincBundle.End.IsAsymptotic.tendsto_rate`: **the limits of the
  values and of the rates**.
-/

open scoped ContDiff Manifold Quaternion Topology
open Filter Manifold MeasureTheory MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {v : M → PairSpace} {e : S.End} {x : MonopoleFloer.Field e.datum.Slice}
  {r δ : ℝ} (h : e.IsAsymptotic v x r δ) (hδ : 0 < δ) (hv : S.pairs.IsSmooth v)
  (hx : IsSmoothField x) {q : MonopoleFloer.Field e.datum.Slice → MonopoleFloer.Field e.datum.Slice}
  (hq : IsTame e.datum.isLocalFrameOn e.datum.field q)
include h hδ hv hx hq

/-- The values of the slices tend to that of the limit. -/
theorem SpincBundle.End.IsAsymptotic.tendsto_perturbedValue :
    Tendsto (fun s => perturbedValue e.datum.isLocalFrameOn e.datum.field q
      (e.slice v (e.sign * s))) atTop
        (𝓝 (perturbedValue e.datum.isLocalFrameOn e.datum.field q x)) := by
  have h' : (e.perturb hq).IsAsymptotic v x r δ := ⟨h.time_eq_zero, h.pathNorm_le⟩
  have h1 := (h'.tendsto_functional hδ hv hx).sub_const ((e.perturb hq).datum.functional 0)
  rw [← (e.perturb hq).datum.perturbedValue_perturbation hx] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact ((e.perturb hq).datum.perturbedValue_perturbation (Neck.isSmoothField_slice hv
    ((e.mem_times _).2 (show 0 < e.sign * (e.sign * s) by
      rwa [← mul_assoc, e.sign_mul_self, one_mul])))).symm

omit hq in
/-- The slices far out on an end, as a smooth path with a limit. -/
theorem SpincBundle.End.IsAsymptotic.exists_tendsToField {a : ℝ} (ha : 0 < a) :
    ∃ z : ℝ → MonopoleFloer.Field e.datum.Slice, IsSmoothFamily z ∧
      (∀ s ≥ a, z s = e.slice v (e.sign * s)) ∧ TendsToField e.datum.frame atTop z x := by
  have hs (s : ℝ) : e.sign * (e.sign * s) = s := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  obtain ⟨_, z, hz, h1⟩ := Neck.exists_path_of_margin e.toNeck hv (J := {t | a ≤ e.sign * t})
    (half_pos ha) fun t ht s hs' => (e.mem_times s).2 (by
      have ht : a ≤ e.sign * t := ht
      rcases mul_self_eq_one_iff.1 e.sign_mul_self with h2 | h2 <;> rw [h2] at ht ⊢ <;>
        linarith [hs'.1, hs'.2])
  have hz' : IsSmoothFamily fun s => z (e.sign * s) :=
    isSmoothFamily_comp ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
      (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩ (contDiff_const.mul contDiff_id)
  have h2 (s : ℝ) (h : a ≤ s) : z (e.sign * s) = e.slice v (e.sign * s) :=
    (h1 (e.sign * s) (show a ≤ e.sign * (e.sign * s) by rwa [hs])).self_of_nhds.2
  refine ⟨fun s => z (e.sign * s), hz', h2, (tendsToField_iff e.datum.isLocalFrameOn
    (MonopoleKnot.isSmoothField_slice hz') hx).2 fun k => ?_⟩
  obtain ⟨C, hC⟩ := h.exists_fieldNorm_slice_sub_le hv hx k
  have h3 : Tendsto (fun s => C * Real.exp (-δ * s)) atTop (𝓝 0) :=
    mul_zero C ▸ (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C
  refine squeeze_zero' (.of_forall fun s => Real.sqrt_nonneg _) ?_ h3
  filter_upwards [eventually_gt_atTop (max r 0), eventually_ge_atTop a] with s hs1 hs2
  have h4 := hC (e.sign * s) ((hs s).symm ▸ hs1)
  rwa [hs, ← h2 s hs2] at h4

/-- The rates of the slices tend to that of the limit. -/
theorem SpincBundle.End.IsAsymptotic.tendsto_rate (h0 : x.2 ≠ 0) :
    (∀ᶠ s in atTop, (e.slice v (e.sign * s)).2 ≠ 0) ∧
    Tendsto (fun s => rate e.datum.isLocalFrameOn e.datum.field q
      (blowUp e.datum.frame (e.slice v (e.sign * s)))) atTop
        (𝓝 (rate e.datum.isLocalFrameOn e.datum.field q (blowUp e.datum.frame x))) := by
  have he := e.datum.isLocalFrameOn
  obtain ⟨z, hz, h1, h2⟩ := h.exists_tendsToField hδ hv hx one_pos
  have hz' := MonopoleKnot.isSmoothField_slice hz
  have h3 : ∀ᶠ s in atTop, (z s).2 ≠ 0 := by
    have h4 : Tendsto (fun s => (blowUp e.datum.frame (z s)).radius) atTop
      (𝓝 (blowUp e.datum.frame x).radius) := (tendsToPoint_blowUp he hz' hx h0 h2).2.1
    filter_upwards [h4.eventually_const_lt (isConfiguration_blowUp he hx h0).2] with s hs h5
    simp [blowUp, h5] at hs
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (h3.and (eventually_ge_atTop 1))
  have h4 : (fun s => z (max s s₀)) =ᶠ[atTop] z := by
    filter_upwards [eventually_ge_atTop s₀] with s hs
    rw [max_eq_left hs]
  have h5 : TendsToField e.datum.frame atTop (fun s => z (max s s₀)) x :=
    (tendsToField_iff he (fun s => hz' _) hx).2 fun k =>
      ((tendsToField_iff he hz' hx).1 h2 k).congr'
        (h4.symm.fun_comp fun w => fieldNorm e.datum.frame k (w - x))
  refine ⟨?_, (tendsto_rate_of_isConfiguration e.datum.contMDiff_field e.datum.field_ne_zero hq
    (fun s => (isConfiguration_blowUp he (hz' _) (hs₀ _ (le_max_right s s₀)).1).1)
    (isConfiguration_blowUp he hx h0).1 (tendsToPoint_blowUp he (fun s => hz' _) hx h0 h5)).congr'
      ?_⟩
  · filter_upwards [h3, eventually_ge_atTop 1] with s hs hs1
    rwa [← h1 s hs1]
  · filter_upwards [h4, eventually_ge_atTop 1] with s hs hs1
    rw [hs, h1 s hs1]

end FurtherProofs.MonopoleKnot
