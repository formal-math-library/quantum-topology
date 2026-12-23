/-
Functions in order for regions in order.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Groups

/-!
# Regions in order

A smooth function on the plane with simple zeros has a region, where it is not negative.  If this
region lies in that of another function, then a positive multiple of the first function is at most
the second one.

## Main result

* `FurtherProofs.SingularCube.IsPicture.exists_le`
-/

open Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- Hadamard's lemma in the first variable. -/
private theorem exists_eq_add_mul {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ∃ W : ℝ × ℝ → ℝ, ContDiff ℝ ∞ W ∧ (∀ q, G q = G (0, q.2) + q.1 * W q) ∧
      ∀ y, W (0, y) = fderiv ℝ G (0, y) (1, 0) := by
  have hG' : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have hψ : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => fderiv ℝ G (p.2 * p.1.1, p.1.2) (1, 0) :=
    (hG'.comp (by fun_prop)).clm_apply contDiff_const
  refine ⟨fun q => ∫ s in (0 : ℝ)..1, fderiv ℝ G (s * q.1, q.2) (1, 0),
    contDiff_intervalIntegral_of_contDiff
      (ψ := fun (q : ℝ × ℝ) s => fderiv ℝ G (s * q.1, q.2) (1, 0)) hψ, fun q => ?_, fun y => ?_⟩
  · have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => G (s * q.1, q.2))
        (q.1 * fderiv ℝ G (s * q.1, q.2) (1, 0)) s := fun s _ => by
      have h1 : HasDerivAt (fun s : ℝ => (s * q.1, q.2)) (q.1 • ((1 : ℝ), (0 : ℝ))) s := by
        simpa using ((hasDerivAt_id s).mul_const q.1).prodMk (hasDerivAt_const s q.2)
      have h2 := (hG.differentiable (by simp) (s * q.1, q.2)).hasFDerivAt.comp_hasDerivAt s h1
      rwa [map_smul, smul_eq_mul] at h2
    have hc : Continuous fun s : ℝ => fderiv ℝ G (s * q.1, q.2) (1, 0) :=
      hψ.continuous.comp (continuous_const.prodMk continuous_id : Continuous fun s : ℝ => (q, s))
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hc.const_mul q.1).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul, one_mul, zero_mul] at h3
    rw [h3, add_sub_cancel]
  · simp

/-- Near a common simple zero. -/
private theorem exists_mul_le {f₁ f₂ : ℂ → ℝ} (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂)
    (h : ∀ z, (0 ≤ f₁ z → 0 ≤ f₂ z) ∧ (0 < f₁ z → 0 < f₂ z)) {p : ℂ} (hp₁ : f₁ p = 0)
    (hp₂ : f₂ p = 0) (hd₁ : fderiv ℝ f₁ p ≠ 0) (hd₂ : fderiv ℝ f₂ p ≠ 0) :
    ∃ q : ℂ → ℝ, ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ q z ∧ 0 < q z ∧ q z * f₁ z ≤ f₂ z := by
  obtain ⟨e, hpe, -, hef, he, hei⟩ := PlaneCurve.exists_chart isOpen_univ (mem_univ p)
    h₂.contDiffOn hd₂
  have hpe' := e.map_source hpe
  obtain ⟨G, hGs, hG⟩ : ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ ∀ᶠ q in 𝓝 (e p), G q = f₁ (e.symm q) := by
    obtain ⟨χ, hχ, -, hχe, -, O, hO, hpO, hχ1⟩ := DiracSystem.exists_cutoff
      (isCompact_singleton (x := e p)) e.open_target (singleton_subset_iff.2 hpe')
    refine ⟨_, DiracSystem.contDiff_smul_of_contDiffOn e.open_target hχ hχe
      (h₁.comp_contDiffOn hei), ?_⟩
    filter_upwards [hO.mem_nhds (hpO rfl)] with q hq
    rw [hχ1 q hq, one_smul, Function.comp_apply]
  obtain ⟨W, hW, hGW, hW0⟩ := exists_eq_add_mul hGs
  have hep : e p = (0, (e p).2) := Prod.ext ((hef p hpe).trans hp₂) rfl
  have hN : ∀ᶠ q in 𝓝 (e p), q.1 ≤ 0 → G q ≤ 0 := by
    filter_upwards [hG, e.open_target.mem_nhds hpe'] with q hq hq' hq0
    rw [hq]
    refine not_lt.1 fun h1 => hq0.not_gt ?_
    rw [← e.right_inv hq', hef _ (e.map_target hq')]
    exact (h _).2 h1
  have hG0 : G (e p) = 0 := by
    rw [hG.self_of_nhds, e.left_inv hpe, hp₁]
  -- the derivative in the first direction is positive
  have hGd := (hGs.differentiable (by simp) (e p)).hasFDerivAt
  have hd0 : fderiv ℝ G (e p) ≠ 0 := fun h0 => by
    refine hd₁ ?_
    have h3 : f₁ =ᶠ[𝓝 p] G ∘ e := by
      filter_upwards [(e.continuousAt hpe).eventually hG, e.open_source.mem_nhds hpe] with z hz hz'
      rw [Function.comp_apply, hz, e.left_inv hz']
    rw [h3.fderiv_eq, fderiv_comp p hGd.differentiableAt
      ((he.contDiffAt (e.open_source.mem_nhds hpe)).differentiableAt (by simp)), h0,
      ContinuousLinearMap.zero_comp]
  have hline (v : ℝ × ℝ) : HasDerivAt (fun t : ℝ => G (e p + t • v)) (fderiv ℝ G (e p) v) 0 :=
    hGd.hasLineDerivAt v
  have hcont (v : ℝ × ℝ) : Tendsto (fun t : ℝ => e p + t • v) (𝓝 0) (𝓝 (e p)) := by
    have h3 : Continuous fun t : ℝ => e p + t • v := by fun_prop
    simpa using h3.tendsto 0
  have hy0 : fderiv ℝ G (e p) (0, 1) = 0 := by
    refine IsLocalMax.hasDerivAt_eq_zero ?_ (hline (0, 1))
    filter_upwards [(hcont (0, 1)).eventually hN] with t ht
    rw [zero_smul, add_zero, hG0]
    exact ht (by rw [hep]; simp)
  have hx0 : 0 ≤ fderiv ℝ G (e p) (1, 0) := by
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hline (1, 0))).mono_left
      (nhdsLT_le_nhdsNE 0)) ?_
    filter_upwards [self_mem_nhdsWithin, (hcont (1, 0)).eventually hN |>.filter_mono
      nhdsWithin_le_nhds] with t ht ht'
    rw [slope_def_field, zero_smul, add_zero, hG0, sub_zero, sub_zero]
    exact div_nonneg_of_nonpos (ht' (by rw [hep]; simpa using ht.le)) ht.le
  have hWp : 0 < W (e p) := by
    rw [hep, hW0, ← hep]
    refine lt_of_le_of_ne hx0 fun h3 => hd0 (ContinuousLinearMap.ext fun v => ?_)
    have h4 : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [h4, map_add, map_smul, map_smul, ← h3, hy0]
    simp
  refine ⟨fun z => (W (e z))⁻¹, ?_⟩
  have hc := e.continuousAt hpe
  have hc' : Tendsto (fun z => ((0 : ℝ), (e z).2)) (𝓝 p) (𝓝 (e p)) := by
    have h3 : ContinuousAt (fun z => ((0 : ℝ), (e z).2)) p := continuousAt_const.prodMk hc.snd
    rwa [ContinuousAt, ← hep] at h3
  filter_upwards [hc.eventually hG, e.open_source.mem_nhds hpe, hc'.eventually hN,
    hc.eventually (hW.continuous.continuousAt.eventually_const_lt hWp)] with z hz hzs hz0 hzW
  refine ⟨(hW.contDiffAt.comp z (he.contDiffAt (e.open_source.mem_nhds hzs))).inv hzW.ne',
    inv_pos.2 hzW, ?_⟩
  rw [e.left_inv hzs] at hz
  rw [inv_mul_le_iff₀ hzW, ← hz, hGW, ← hef z hzs, mul_comm (W _)]
  linarith [hz0 le_rfl]

/-- **Regions in order have functions in order.** -/
theorem IsPicture.exists_le {o f₁ f₂ : ℂ → ℝ} (h₁ : IsPicture o f₁) (h₂ : IsPicture o f₂)
    (h : ∀ z, (0 ≤ f₁ z → 0 ≤ f₂ z) ∧ (0 < f₁ z → 0 < f₂ z)) :
    ∃ g, IsPicture o g ∧ (∀ z, g z = 0 ↔ f₁ z = 0) ∧ g ≤ f₂ := by
  obtain ⟨r, hr⟩ : ∃ r, ∀ z : ℂ, r < ‖z‖ → f₁ z = o z ∧ f₂ z = o z := by
    obtain ⟨K, hK, hKe⟩ := mem_cocompact.1 (h₁.eventuallyEq.and h₂.eventuallyEq)
    obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
    exact ⟨r, fun z hz => hKe fun h3 => (hr z h3).not_gt hz⟩
  let S (z : ℂ) : Set ℝ := {c | 0 < c ∧ c * f₁ z ≤ f₂ z ∧ (r + 1 ≤ ‖z‖ → c = 1)}
  have hS (z : ℂ) : Convex ℝ (S z) := by
    rintro c ⟨hc, hc', hc''⟩ d ⟨hd, hd', hd''⟩ a b ha hb hab
    refine ⟨convex_Ioi (0 : ℝ) hc hd ha hb hab, ?_, fun hz => ?_⟩
    swap
    · rw [hc'' hz, hd'' hz]
      simpa using hab
    have h3 := add_le_add (mul_le_mul_of_nonneg_left hc' ha) (mul_le_mul_of_nonneg_left hd' hb)
    rw [← add_mul, hab, one_mul] at h3
    exact (by simp; ring : (a • c + b • d) * f₁ z = _).trans_le h3
  have hloc (p : ℂ) : ∃ U ∈ 𝓝 p, ∃ q : ℂ → ℝ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ q U ∧
      ∀ z ∈ U, q z ∈ S z := by
    have hcf₁ := h₁.contDiff.continuous
    have hcf₂ := h₂.contDiff.continuous
    rcases lt_or_ge r ‖p‖ with hp | hp
    · exact ⟨_, continuous_norm.continuousAt.eventually_const_lt hp, fun _ => 1, contMDiffOn_const,
        fun z hz => ⟨one_pos, by rw [(hr z hz).1, (hr z hz).2, one_mul], fun _ => rfl⟩⟩
    have hp' : ∀ᶠ z in 𝓝 p, ‖z‖ < r + 1 :=
      continuous_norm.continuousAt.eventually_lt_const (by linarith)
    have hconst {c : ℝ} (hc : 0 < c) (hcp : c * f₁ p < f₂ p) : ∃ U ∈ 𝓝 p, ∃ q : ℂ → ℝ,
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ q U ∧ ∀ z ∈ U, q z ∈ S z := by
      have h3 : ∀ᶠ z in 𝓝 p, c * f₁ z < f₂ z :=
        (hcf₁.const_mul c).continuousAt.eventually_lt hcf₂.continuousAt hcp
      exact ⟨_, hp'.and h3, fun _ => c, contMDiffOn_const,
        fun z hz => ⟨hc, hz.2.le, fun h4 => (hz.1.not_ge h4).elim⟩⟩
    rcases lt_trichotomy (f₁ p) 0 with h0 | h0 | h0
    · refine hconst (c := (|f₂ p| + 1) / -f₁ p)
        (div_pos (by positivity) (neg_pos.2 h0)) ?_
      rw [div_mul_eq_mul_div, mul_div_assoc, div_neg, div_self h0.ne]
      linarith [neg_abs_le (f₂ p)]
    · rcases ((h p).1 h0.ge).eq_or_lt with h4 | h4
      · obtain ⟨q, hq⟩ := exists_mul_le h₁.contDiff h₂.contDiff h h0 h4.symm (h₁.fderiv_ne_zero h0)
          (h₂.fderiv_ne_zero h4.symm)
        exact ⟨_, hp'.and hq, q, fun z hz => hz.2.1.contMDiffAt.contMDiffWithinAt,
          fun z hz => ⟨hz.2.2.1, hz.2.2.2, fun h4 => (hz.1.not_ge h4).elim⟩⟩
      · exact hconst one_pos (by rwa [h0, mul_zero])
    · have h4 := (h p).2 h0
      refine hconst (c := f₂ p / (2 * f₁ p)) (by positivity) ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  obtain ⟨q, hq⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℂ) (n := ⊤) hS hloc
  have hqs : ContDiff ℝ ∞ q := q.contMDiff.contDiff
  have h0 (z : ℂ) : q z * f₁ z = 0 ↔ f₁ z = 0 := by simp [(hq z).1.ne']
  refine ⟨fun z => q z * f₁ z, ⟨hqs.mul h₁.contDiff, fun {z} hz => ?_, ?_, ?_⟩, h0,
    fun z => (hq z).2.1⟩
  · have h3 := (h0 z).1 hz
    rw [fderiv_fun_mul (hqs.differentiable (by simp) z) (h₁.contDiff.differentiable (by simp) z),
      h3, zero_smul, add_zero]
    exact smul_ne_zero (hq z).1.ne' (h₁.fderiv_ne_zero h3)
  · filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (r + 1))] with z hz
    rw [(hq z).2.2 hz, one_mul, (hr z (by linarith)).1]
  · have h3 : (fun z => q z * f₁ z) ⁻¹' {0} = f₁ ⁻¹' {0} := ext h0
    rw [h3]
    exact h₁.finite

end FurtherProofs.SingularCube
