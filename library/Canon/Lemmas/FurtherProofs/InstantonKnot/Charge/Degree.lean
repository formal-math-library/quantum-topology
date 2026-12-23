/-
The zeros of a section as the difference of the charges of two connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.LocalDegree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureTransform

/-!
# The charge and the zeros of a section

Let `w` be a section of a bundle of quaternion algebras with finitely many zeros, none of them
degenerate, and of norm one outside a compact set.  The transform of a connection by `w / |w|`,
changed near the zeros so as to be smooth there, has another charge: the difference is the number of
zeros, counted with the signs of the Jacobians.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isConnection_cutoff`: the transform with a cut-off
  near the zeros.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isConnection_charge_sub`: its charge.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (quaternionBasis)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {w : M → ℍ[ℝ]}
  [BoundarylessManifold I M] [T2Space M]

/-- The transform of a connection by a normalised section, with a cut-off near the zeros. -/
theorem isConnection_cutoff (hA : F.IsConnection A) (hw : F.IsSmooth w) {ψ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (h0 : ∀ x, w x = 0 → ψ =ᶠ[𝓝 x] fun _ => 0) :
    F.IsConnection fun x =>
      A x + ψ x • (F.gaugeTransform (fun y => ‖w y‖⁻¹ • w y) A x - A x) := by
  have hO : ∀ x, w x ≠ 0 → ∀ᶠ y in 𝓝 x, F.IsSmoothAt (fun y => ‖w y‖⁻¹ • w y) y ∧
      ‖(fun y => ‖w y‖⁻¹ • w y) y‖ = 1 := fun x hx => by
    filter_upwards [(hw.isSmoothAt x).continuousAt_norm.eventually_ne (norm_ne_zero_iff.2 hx)]
      with y hy
    have h := norm_ne_zero_iff.1 hy
    exact ⟨isSmoothAt_normalize (hw.isSmoothAt y) h, norm_smul_inv_norm h⟩
  refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩
  · by_cases hx : w x = 0
    · refine (hA.1.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [h0 x hx] with y hy
      rw [hy, zero_smul, add_zero]
    · refine ((hA.1.isSmoothAt x).add (((hA.isSmoothAt_gaugeTransform (hO x hx)).1.smul
        (hψ x)).add ((hA.1.isSmoothAt x).smul (hψ x).neg))).congr_of_eventuallyEq
          (.of_forall fun y => ?_)
      simp only [smul_sub, neg_smul]
      rw [sub_eq_add_neg]
  · by_cases hx : w x = 0
    · simp [(h0 x hx).eq_of_nhds, hA.2 x i]
    · have h := (hA.isSmoothAt_gaugeTransform (hO x hx)).2 i
      simp [hA.2 x i, h]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]

/-- **The charge and the zeros of a section** in an open set. -/
theorem exists_isConnection_setIntegral_charge_sub (hE : finrank ℝ E = 4) (hA : F.IsConnection A)
    (hw : F.IsSmooth w) {O L : Set M} (hO : IsOpen O) (hr : ∀ x ∈ O, F.IsRegularAt w x)
    (hfin : {x ∈ O | w x = 0}.Finite) (hL : IsCompact L) (hLO : L ⊆ O) {c : ℝ} (hc : 0 < c)
    (hwL : ∀ x ∈ O, x ∉ L → c ≤ ‖w x‖) :
    ∃ B, F.IsConnection B ∧
      (∀ x ∈ O, x ∉ L → B x = F.gaugeTransform (fun y => ‖w y‖⁻¹ • w y) A x) ∧
      IntegrableOn (fun x => F.chargeDensity B x - F.chargeDensity A x) O T.volume ∧
      ∫ x in O, (F.chargeDensity B x - F.chargeDensity A x) ∂T.volume =
        2 * Real.pi ^ 2 * ∑ p ∈ hfin.toFinset,
          (SignType.sign (quaternionBasis.det fun l => F.deriv l w p) : ℝ) := by
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  choose! S r hSo hpS hSU hr0 hS0 hS using fun p (hp : p ∈ {x ∈ O | w x = 0}) =>
    F.exists_setIntegral_chargeDensity_sub hE hw hp.2 (hr p hp.1)
      (inter_mem (hO.mem_nhds hp.1) ((hU p).2.mem_nhds (hU p).1))
  have hn : Continuous fun x => ‖w x‖ := continuous_iff_continuousAt.2 fun x =>
    (hw.isSmoothAt x).continuousAt_norm
  -- a bound for the norm off the neighbourhoods
  obtain ⟨δ, hδ, hδc, hδr, hδS⟩ : ∃ δ > 0, δ < c ∧ (∀ p ∈ {x ∈ O | w x = 0}, δ < r p) ∧
      ∀ x ∈ O, (∀ p ∈ {x ∈ O | w x = 0}, x ∉ S p) → δ < ‖w x‖ := by
    obtain ⟨m, hm0, hm⟩ := (hL.diff (isOpen_biUnion fun p (hp : p ∈ {x ∈ O | w x = 0}) =>
      hSo p hp)).exists_forall_le' hn.continuousOn (a := 0) fun x hx =>
        norm_pos_iff.2 fun h => hx.2 (mem_biUnion (show x ∈ {x ∈ O | w x = 0} from ⟨hLO hx.1, h⟩)
          (hpS x ⟨hLO hx.1, h⟩))
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < c ∧ δ < m ∧ ∀ p ∈ {x ∈ O | w x = 0}, δ < r p := by
      have h2 : ∀ c > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < c := fun c hc =>
        (gt_mem_nhds hc).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, h2 c hc, h2 m hm0,
        (eventually_all_finite hfin).2 fun p hp => h2 _ (hr0 p hp)] with δ h3 h4 h5 h6
      exact ⟨h3, h4, h5, h6⟩
    obtain ⟨δ, h0, h3, h4, h5⟩ := h1.exists
    refine ⟨δ, h0, h3, h5, fun x hxO hx => ?_⟩
    by_cases hxL : x ∈ L
    · exact h4.trans_le (hm x ⟨hxL, fun h => by
        obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 h
        exact hx p hp hxp⟩)
    · exact h3.trans_le (hwL x hxO hxL)
  have hδ2 : (δ / 2) ^ 2 < δ ^ 2 := pow_lt_pow_left₀ (half_lt_self hδ) (half_pos hδ).le two_ne_zero
  obtain ⟨η, hη, hη0, hη1⟩ : ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ t ≤ (δ / 2) ^ 2, η t = 0) ∧
      ∀ t, δ ^ 2 ≤ t → η t = 1 := by
    refine ⟨fun t => Real.smoothTransition ((t - (δ / 2) ^ 2) / (δ ^ 2 - (δ / 2) ^ 2)),
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
      fun t ht => ?_, fun t ht => ?_⟩
    · exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (sub_pos.2 hδ2).le)
    · exact Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hδ2)).2 (by linarith))
  let ψ : M → ℝ := fun x => η (‖w x‖ ^ 2)
  have hψ : ContMDiff I 𝓘(ℝ) ∞ ψ := by
    have h1 := hw.contMDiff_inner hw
    simp only [real_inner_self_eq_norm_sq] at h1
    exact hη.contMDiff.comp h1
  have hψ0 : ∀ x, w x = 0 → ψ =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    have h1 : ‖w x‖ < δ / 2 := by rw [hx, norm_zero]; exact half_pos hδ
    filter_upwards [hn.continuousAt.eventually_lt_const h1] with y hy
    exact hη0 _ (pow_le_pow_left₀ (norm_nonneg _) hy.le 2)
  let B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := fun x =>
    A x + ψ x • (F.gaugeTransform (fun y => ‖w y‖⁻¹ • w y) A x - A x)
  have hB : F.IsConnection B := isConnection_cutoff hA hw hψ hψ0
  have hBδ : ∀ x, δ ≤ ‖w x‖ → B x = F.gaugeTransform (fun y => ‖w y‖⁻¹ • w y) A x := fun x hx => by
    have h1 : ψ x = 1 := hη1 _ (pow_le_pow_left₀ hδ.le hx 2)
    simp only [B, h1, one_smul, add_sub_cancel]
  have hq : ∀ x, δ < ‖w x‖ → F.chargeDensity B x - F.chargeDensity A x = 0 := fun x hx => by
    have h0 : w x ≠ 0 := norm_pos_iff.1 (hδ.trans hx)
    have h1 : B =ᶠ[𝓝 x] F.gaugeTransform (fun y => ‖w y‖⁻¹ • w y) A := by
      filter_upwards [hn.continuousAt.eventually_const_lt hx] with y hy using hBδ y hy.le
    rw [chargeDensity_congr h1, chargeDensity_gaugeTransform (hA.1.isDiffAt x)
      (isSmoothAt_normalize (hw.isSmoothAt x) h0)
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 h0)) h0), sub_self]
  have hL1 : ∀ x ∈ O, x ∉ L → δ < ‖w x‖ := fun x hxO hx => hδc.trans_le (hwL x hxO hx)
  have hi : IntegrableOn (fun x => F.chargeDensity B x - F.chargeDensity A x) O T.volume := by
    have := T.isLocallyFiniteMeasure_volume
    refine (((continuous_chargeDensity hB).sub (continuous_chargeDensity hA)).continuousOn
      |>.integrableOn_compact hL).of_forall_sdiff_eq_zero hO.measurableSet fun x hx =>
        hq x (hL1 x hx.1 hx.2)
  have hSO : ∀ p ∈ {x ∈ O | w x = 0}, S p ⊆ O := fun p hp x hx => (hSU p hp hx).1
  refine ⟨B, hB, fun x hxO hx => hBδ x (hL1 x hxO hx).le, hi, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO.measurableSet
      (s := ⋃ p ∈ hfin.toFinset, S p) (iUnion₂_subset fun p hp => hSO p (hfin.mem_toFinset.1 hp))
      fun x hx => hq x (hδS x hx.1 fun p hp hxp => hx.2 (mem_biUnion (hfin.mem_toFinset.2 hp) hxp)),
    integral_biUnion_finset _ (fun p hp => (hSo p (hfin.mem_toFinset.1 hp)).measurableSet) ?_
      fun p hp => hi.mono_set (hSO p (hfin.mem_toFinset.1 hp)), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 := hfin.mem_toFinset.1 hp
    exact hS p hp0 hA hB δ (hδr p hp0) hδ fun x _ hx => hBδ x hx.le
  · intro p hp q hq hpq
    have hp' := hfin.mem_toFinset.1 (Finset.mem_coe.1 hp)
    have hq' := hfin.mem_toFinset.1 (Finset.mem_coe.1 hq)
    exact (hUd hp' hq' hpq).mono (fun x hx => (hSU p hp' hx).2) fun x hx => (hSU q hq' hx).2

/-- **The charge and the zeros of a section.** -/
theorem exists_isConnection_charge_sub (hE : finrank ℝ E = 4) (hA : F.IsConnection A)
    (hw : F.IsSmooth w) (hr : ∀ x, F.IsRegularAt w x) (hfin : {x | w x = 0}.Finite) {L : Set M}
    (hL : IsCompact L) (hwL : ∀ x ∉ L, ‖w x‖ = 1) :
    ∃ B, F.IsConnection B ∧
      (∀ x ∉ L, B x = F.gaugeTransform (fun y => ‖w y‖⁻¹ • w y) A x) ∧
      Integrable (fun x => F.chargeDensity B x - F.chargeDensity A x) T.volume ∧
      ∫ x, (F.chargeDensity B x - F.chargeDensity A x) ∂T.volume =
        2 * Real.pi ^ 2 * ∑ p ∈ hfin.toFinset,
          (SignType.sign (quaternionBasis.det fun l => F.deriv l w p) : ℝ) := by
  have hfin' : {x ∈ (univ : Set M) | w x = 0}.Finite := by simpa using hfin
  have h0 : hfin'.toFinset = hfin.toFinset := Finset.ext fun x => by simp
  obtain ⟨B, hB, hBL, hi, h⟩ := exists_isConnection_setIntegral_charge_sub hE hA hw isOpen_univ
    (fun x _ => hr x) hfin' hL (subset_univ L) one_pos fun x _ hx => (hwL x hx).ge
  rw [setIntegral_univ, h0] at h
  exact ⟨B, hB, fun x hx => hBL x (mem_univ x) hx, integrableOn_univ.1 hi, h⟩

end FurtherProofs.InstantonKnot.QuaternionBundle
