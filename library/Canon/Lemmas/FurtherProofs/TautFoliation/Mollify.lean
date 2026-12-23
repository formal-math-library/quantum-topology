/-
Smoothing of Lipschitz maps, with the values of a bilinear form in the map and its derivative.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Smoothing of Lipschitz maps

Let `a : E → F` be a Lipschitz map and `Q` a bilinear form on `F` and the linear maps from `E` to
`F`, such as `α ∧ dα` for one-forms.  If `Q (a z) (Da z)` is bounded from below almost everywhere
on an open set, then `a` can be made smooth on a compact part of this set by a small change that
keeps such a bound.

## Main results

* `FurtherProofs.TautFoliation.hasFDerivAt_normed_convolution`: the derivative of a mollified
  Lipschitz map is the mollified derivative.
* `FurtherProofs.TautFoliation.exists_contDiff_forall_ae_le`: the smoothing.
-/

open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology NNReal ContDiff Convolution

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.TautFoliation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : ℝ≥0} {a : E → F}

/-- The derivative of a mollified Lipschitz map is the mollification of its derivative. -/
theorem hasFDerivAt_normed_convolution (ha : LipschitzWith K a) (φ : ContDiffBump (0 : E)) (z : E) :
    Integrable (fun t => φ.normed μ t • fderiv ℝ a (z - t)) μ ∧
      HasFDerivAt (φ.normed μ ⋆[lsmul ℝ ℝ, μ] a)
        (∫ t, φ.normed μ t • fderiv ℝ a (z - t) ∂μ) z := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hc : ∀ x, Continuous fun t => φ.normed μ t • a (x - t) := fun x =>
    φ.continuous_normed.smul (ha.continuous.comp (by fun_prop))
  refine hasFDerivAt_integral_of_dominated_loc_of_lip (bound := fun t => φ.normed μ t * K)
    univ_mem (Eventually.of_forall fun x => (hc x).aestronglyMeasurable)
    ((hc z).integrable_of_hasCompactSupport φ.hasCompactSupport_normed.smul_right) ?_ ?_
    (φ.integrable_normed.mul_const _) ?_
  · refine φ.continuous_normed.aestronglyMeasurable.smul ?_
    borelize (E →L[ℝ] F)
    exact ((measurable_fderiv ℝ a).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun t => LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    have h0 : (0 : ℝ) ≤ φ.normed μ t * K := mul_nonneg (φ.nonneg_normed t) K.2
    rw [Real.coe_nnabs, abs_of_nonneg h0, lsmul_apply, lsmul_apply, dist_smul₀,
      Real.norm_of_nonneg (φ.nonneg_normed t), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
    simpa using ha.dist_le_mul (x - t) (y - t)
  · have h1 : ∀ᵐ t ∂μ, DifferentiableAt ℝ a (z - t) :=
      (quasiMeasurePreserving_sub_left μ z).ae ha.ae_differentiableAt
    refine h1.mono fun t ht => ?_
    exact (ht.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const t)).const_smul _

omit [FiniteDimensional ℝ F] in
/-- The mollified derivative is bounded by the Lipschitz constant. -/
theorem norm_integral_normed_smul_fderiv_le (ha : LipschitzWith K a) (φ : ContDiffBump (0 : E))
    (z : E) : ‖∫ t, φ.normed μ t • fderiv ℝ a (z - t) ∂μ‖ ≤ K := by
  refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const (K : ℝ))
    (Eventually.of_forall fun t => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ ha) (φ.nonneg_normed t)
  · rw [integral_mul_const, φ.integral_normed, one_mul]

/-- A lower bound of `Q (a z) (Da z)` near a point is nearly one for the mollified derivative. -/
theorem sub_le_apply_integral_fderiv (ha : LipschitzWith K a) (φ : ContDiffBump (0 : E))
    (Q : F →L[ℝ] (E →L[ℝ] F) →L[ℝ] ℝ) {δ : ℝ} {z : E}
    (h : ∀ᵐ w ∂μ, w ∈ ball z φ.rOut → δ ≤ Q (a w) (fderiv ℝ a w)) :
    δ - ‖Q‖ * (K * φ.rOut) * K ≤ Q (a z) (∫ t, φ.normed μ t • fderiv ℝ a (z - t) ∂μ) := by
  have hi := (hasFDerivAt_normed_convolution (μ := μ) ha φ z).1
  rw [← (Q (a z)).integral_comp_comm hi]
  have h1 : ∫ t, φ.normed μ t * (δ - ‖Q‖ * (K * φ.rOut) * K) ∂μ = δ - ‖Q‖ * (K * φ.rOut) * K := by
    rw [integral_mul_const, φ.integral_normed, one_mul]
  rw [← h1]
  refine integral_mono_ae (φ.integrable_normed.mul_const _) ((Q (a z)).integrable_comp hi) ?_
  filter_upwards [(quasiMeasurePreserving_sub_left μ z).ae h] with t ht
  simp only [map_smul, smul_eq_mul]
  rcases eq_or_ne (φ.normed μ t) 0 with h0 | h0
  · rw [h0, zero_mul, zero_mul]
  have ht' : t ∈ ball 0 φ.rOut := φ.support_normed_eq (μ := μ) ▸ h0
  have hd : ‖a z - a (z - t)‖ ≤ K * φ.rOut := by
    refine (ha.norm_sub_le z (z - t)).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    rw [sub_sub_cancel]
    exact (mem_ball_zero_iff.1 ht').le
  have h2 := ht (by rw [mem_ball, dist_eq_norm]; simpa using ht')
  have h3 : |Q (a z - a (z - t)) (fderiv ℝ a (z - t))| ≤ ‖Q‖ * (K * φ.rOut) * K :=
    (Q.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hd (norm_nonneg Q))
      (norm_fderiv_le_of_lipschitz ℝ ha) (norm_nonneg _) (by have := φ.rOut_pos; positivity))
  refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
  have h4 := (abs_le.1 h3).1
  rw [map_sub, sub_apply] at h4
  linarith

/-- **Smoothing of a Lipschitz map.** A lower bound of `Q (a z) (Da z)` persists, up to a factor,
when `a` is made smooth where the cut-off function `χ` is one. -/
theorem exists_contDiff_forall_ae_le (ha : LipschitzWith K a) (Q : F →L[ℝ] (E →L[ℝ] F) →L[ℝ] ℝ)
    {U : Set E} (hU : IsOpen U) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᵐ w ∂μ, w ∈ U → δ ≤ Q (a w) (fderiv ℝ a w)) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ U) (h01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) {η : ℝ}
    (hη : 0 < η) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ (∀ z, ‖g z - a z‖ ≤ η) ∧ ∀ᵐ w ∂μ, w ∈ U →
      δ / 2 ≤ Q (a w + χ w • (g w - a w)) (fderiv ℝ (fun z => a z + χ z • (g z - a z)) w) := by
  obtain ⟨A, hA⟩ := hc.isCompact.exists_bound_of_continuousOn ha.continuous.continuousOn
  obtain ⟨C, hC⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  obtain ⟨r₀, hr₀, hU₀⟩ := hc.isCompact.exists_thickening_subset_open hU hs
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- the radius of the mollifier
  let B : ℝ := ‖Q‖ * K * (K + |A| * C + (K + C))
  have hB : 0 ≤ B := by positivity
  obtain ⟨r, hr, hr0, hrη, hr1, hrB⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ K * r ≤ η ∧ K * r ≤ 1 ∧
      B * r ≤ δ / 2 := by
    have h1 : ∀ {c d : ℝ}, 0 < d → ∀ᶠ r in 𝓝[>] (0 : ℝ), c * r ≤ d := fun {c d} hd => by
      have : Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left nhdsWithin_le_nhds
      exact this.eventually (ge_mem_nhds hd)
    obtain ⟨r, h⟩ := (eventually_mem_nhdsWithin.and ((h1 (c := 1) hr₀).and ((h1 (c := K) hη).and
      ((h1 (c := K) one_pos).and (h1 (c := B) (half_pos hδ)))))).exists
    exact ⟨r, h.1, by simpa using h.2.1, h.2.2⟩
  let φ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let g : E → F := φ.normed μ ⋆[lsmul ℝ ℝ, μ] a
  have hg : ContDiff ℝ ∞ g := φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed ha.continuous.locallyIntegrable
  have hga : ∀ z, ‖g z - a z‖ ≤ K * r := fun z => by
    rw [← dist_eq_norm]
    refine φ.dist_normed_convolution_le ha.continuous.aestronglyMeasurable fun x hx => ?_
    exact (ha.dist_le_mul x z).trans (mul_le_mul_of_nonneg_left (mem_ball.1 hx).le K.2)
  refine ⟨g, hg, fun z => (hga z).trans hrη, ?_⟩
  filter_upwards [h, ha.ae_differentiableAt] with w hw hd hwU
  by_cases hws : w ∈ tsupport χ
  · have hφU : ∀ᵐ x ∂μ, x ∈ ball w φ.rOut → δ ≤ Q (a x) (fderiv ℝ a x) := h.mono fun x hx hxw =>
      hx (hU₀ (mem_thickening_iff.2 ⟨w, hws, (mem_ball.1 hxw).trans_le hr0⟩))
    have h1 := sub_le_apply_integral_fderiv ha φ Q hφU
    have h2 := norm_integral_normed_smul_fderiv_le (μ := μ) ha φ w
    have h3 := (hasFDerivAt_normed_convolution (μ := μ) ha φ w).2
    set G : E →L[ℝ] F := ∫ t, φ.normed μ t • fderiv ℝ a (w - t) ∂μ
    have h4 : HasFDerivAt (fun z => a z + χ z • (g z - a z)) (fderiv ℝ a w +
        (χ w • (G - fderiv ℝ a w) + (fderiv ℝ χ w).smulRight (g w - a w))) w :=
      hd.hasFDerivAt.add ((hχ.differentiable (by simp) w).hasFDerivAt.smul (h3.sub hd.hasFDerivAt))
    have hD := norm_fderiv_le_of_lipschitz ℝ ha (x₀ := w)
    have hS : ‖(fderiv ℝ χ w).smulRight (g w - a w)‖ ≤ C * (K * r) := by
      rw [norm_smulRight_apply]
      exact mul_le_mul (hC w) (hga w) (norm_nonneg _) hC0
    have hb := fun (p : F) (L : E →L[ℝ] F) {c d : ℝ} (hc : ‖p‖ ≤ c) (hd : ‖L‖ ≤ d) =>
      (abs_le.1 ((Q.le_opNorm₂ p L).trans (mul_le_mul (mul_le_mul_of_nonneg_left hc (norm_nonneg Q))
        hd (norm_nonneg L) (mul_nonneg (norm_nonneg Q) ((norm_nonneg p).trans hc))))).1
    have hp := hb (a w) _ ((hA w hws).trans (le_abs_self A)) hS
    have he1 := hb _ _ (hga w) hD
    have he2 := hb _ _ (hga w) h2
    have he3 := hb _ _ (hga w) hS
    have hw := hw hwU
    obtain ⟨h0, h1'⟩ := h01 w
    rw [h4.fderiv]
    generalize (fderiv ℝ χ w).smulRight (g w - a w) = S at *
    generalize fderiv ℝ a w = D at *
    generalize g w - a w = e at *
    generalize χ w = t at *
    simp only [map_add, map_sub, map_smul, add_apply, smul_apply, smul_eq_mul]
    have hs2 : ‖Q‖ * (K * r) * (C * (K * r)) ≤ ‖Q‖ * (K * r) * C :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC0 hr1) (by positivity)
    have h1t := sub_nonneg.2 h1'
    have hK : 0 ≤ ‖Q‖ * (K * r) * K := by positivity
    have hC : 0 ≤ ‖Q‖ * (K * r) * C := by positivity
    linarith [mul_le_mul_of_nonneg_left hw h1t, mul_le_mul_of_nonneg_left h1 h0,
      mul_le_mul_of_nonneg_left he1 (mul_nonneg h0 h1t),
      mul_le_mul_of_nonneg_left he2 (mul_nonneg h0 h0),
      mul_le_mul_of_nonneg_left ((neg_le_neg hs2).trans he3) h0,
      mul_le_of_le_one_left hK h1', mul_le_of_le_one_left hC h1',
      show ‖Q‖ * K * (K + |A| * C + (K + C)) * r ≤ δ / 2 from hrB]
  · have he : (fun z => a z + χ z • (g z - a z)) =ᶠ[𝓝 w] a := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hws] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, add_zero]
    have he' := he.self_of_nhds
    beta_reduce at he'
    rw [he.fderiv_eq, he']
    linarith [hw hwU]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Local lower bounds almost everywhere give a common one on a compact set. -/
theorem exists_forall_ae_le_of_isCompact {f : E → ℝ} {s : Set E} (hs : IsCompact s)
    (h : ∀ z ∈ s, ∃ δ > 0, ∀ᶠ w in 𝓝 z ⊓ ae μ, δ ≤ f w) :
    ∃ δ > 0, ∀ᵐ w ∂μ, w ∈ s → δ ≤ f w := by
  refine hs.induction_on (p := fun s => ∃ δ > 0, ∀ᵐ w ∂μ, w ∈ s → δ ≤ f w)
    ⟨1, one_pos, by simp⟩ ?_ ?_ fun z hz => ?_
  · rintro s t hst ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, h.mono fun w hw hws => hw (hst hws)⟩
  · rintro s t ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
    refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
    filter_upwards [h, h'] with w hw hw' hws
    exact hws.elim (fun hws => (min_le_left _ _).trans (hw hws))
      fun hws => (min_le_right _ _).trans (hw' hws)
  · obtain ⟨δ, hδ, h⟩ := h z hz
    obtain ⟨u, hu, v, hv, h⟩ := eventually_inf.1 h
    refine ⟨u, mem_nhdsWithin_of_mem_nhds hu, δ, hδ, ?_⟩
    filter_upwards [hv] with w hw hwu using h w ⟨hwu, hw⟩

/-- **Smoothing in a ball.** A map that is Lipschitz near the points of a closed ball, with a
positive lower bound of `Q (a z) (Da z)`, is changed in a smaller ball by little so that it becomes
smooth in a still smaller ball and keeps these properties. -/
theorem exists_smoothing_ball (Q : F →L[ℝ] (E →L[ℝ] F) →L[ℝ] ℝ) {z₀ : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hl : ∀ z ∈ closedBall z₀ (3 * ρ), ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K a U)
    (hv : ∀ z ∈ closedBall z₀ (3 * ρ), ∃ δ > 0, ∀ᶠ w in 𝓝 z ⊓ ae μ, δ ≤ Q (a w) (fderiv ℝ a w))
    {η : ℝ} (hη : 0 < η) :
    ∃ θ : E → F, (∀ z ∉ closedBall z₀ (2 * ρ), θ z = a z) ∧
      (∀ z ∈ ball z₀ ρ, ContDiffAt ℝ ∞ θ z) ∧ (∀ z, ContDiffAt ℝ ∞ a z → ContDiffAt ℝ ∞ θ z) ∧
      (∀ z ∈ closedBall z₀ (2 * ρ), ‖θ z - a z‖ ≤ η) ∧
      (∀ z ∈ closedBall z₀ (2 * ρ), ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K θ U) ∧
      ∀ z ∈ closedBall z₀ (2 * ρ), ∃ δ > 0, ∀ᶠ w in 𝓝 z ⊓ ae μ, δ ≤ Q (θ w) (fderiv ℝ θ w) := by
  have hB : closedBall z₀ (2 * ρ) ⊆ ball z₀ (3 * ρ) := closedBall_subset_ball (by linarith)
  have hL : LocallyLipschitzOn (closedBall z₀ (3 * ρ)) a := fun z hz => by
    obtain ⟨K, U, hU, h⟩ := hl z hz
    exact ⟨K, U, mem_nhdsWithin_of_mem_nhds hU, h⟩
  obtain ⟨K, hK⟩ := hL.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  obtain ⟨a', ha', he⟩ := hK.extend_finite_dimension
  have he' : ∀ w ∈ ball z₀ (3 * ρ), a =ᶠ[𝓝 w] a' := fun w hw =>
    he.eventuallyEq_of_mem (mem_of_superset (isOpen_ball.mem_nhds hw) ball_subset_closedBall)
  obtain ⟨δ, hδ, hv⟩ := exists_forall_ae_le_of_isCompact (isCompact_closedBall _ _) hv
  let χ : ContDiffBump z₀ := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  obtain ⟨g, hg, hga, hgv⟩ := exists_contDiff_forall_ae_le (μ := μ) ha' Q
    (isOpen_ball (x := z₀) (ε := 3 * ρ)) hδ
    (hv.mono fun w hw hwU => by
      rw [← (he' w hwU).fderiv_eq, ← (he' w hwU).self_of_nhds]
      exact hw (ball_subset_closedBall hwU))
    χ.contDiff χ.hasCompactSupport (χ.tsupport_eq.subset.trans hB)
    (fun z => ⟨χ.nonneg, χ.le_one⟩) hη
  have hθ : ∀ w ∈ ball z₀ (3 * ρ), (fun z => a z + χ z • (g z - a z)) =ᶠ[𝓝 w]
      fun z => a' z + χ z • (g z - a' z) := fun w hw => (he' w hw).mono fun z hz => by
    beta_reduce
    rw [hz]
  refine ⟨fun z => a z + χ z • (g z - a z), fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz => ⟨δ / 2, half_pos hδ, ?_⟩⟩
  · beta_reduce
    rw [χ.zero_of_le_dist (not_le.1 hz).le, zero_smul, add_zero]
  · refine (hg.contDiffAt (x := z)).congr_of_eventuallyEq ?_
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hz] with w hw
    rw [hw, Pi.one_apply, one_smul, add_sub_cancel]
  · exact hz.add (χ.contDiffAt.smul (hg.contDiffAt.sub hz))
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg χ.nonneg,
      (he' z (hB hz)).self_of_nhds]
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hga z)
  · have h1 : ContDiffAt ℝ 1 (fun p : F × E => p.1 + χ p.2 • (g p.2 - p.1)) (a' z, z) :=
      contDiffAt_fst.add ((χ.contDiffAt.comp _ contDiffAt_snd).smul
        (((hg.of_le (by simp)).contDiffAt.comp _ contDiffAt_snd).sub contDiffAt_fst))
    obtain ⟨K', t, ht, h1⟩ := h1.exists_lipschitzOnWith
    obtain ⟨L, h2⟩ : ∃ L, LipschitzWith L fun x => (a' x, x) := ⟨_, ha'.prodMk LipschitzWith.id⟩
    obtain ⟨U, hU, hUθ⟩ := (hθ z (hB hz)).exists_mem
    have h3 := h1.comp (h2.lipschitzOnWith (s := (fun x => (a' x, x)) ⁻¹' t ∩ U)) fun _ h => h.1
    refine ⟨K' * L, _, inter_mem (h2.continuous.continuousAt ht) hU, fun x hx y hy => ?_⟩
    rw [hUθ hx.2, hUθ hy.2]
    exact h3 hx hy
  · filter_upwards [(hθ z (hB hz)).eventuallyEq_nhds.filter_mono inf_le_left,
      hgv.filter_mono inf_le_right, mem_inf_of_left (isOpen_ball.mem_nhds (hB hz))] with w h1 h2 h3
    have h4 := h1.self_of_nhds
    beta_reduce at h4
    rw [h1.fderiv_eq, h4]
    exact h2 h3

end FurtherProofs.TautFoliation
