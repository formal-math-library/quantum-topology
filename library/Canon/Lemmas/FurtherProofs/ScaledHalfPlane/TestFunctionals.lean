/-
Functionals on test maps of the plane that annihilate a Cauchy-Riemann operator and the images of a
map under the terms of order zero.
-/
import Canon.Lemmas.FloerAnalysis.LP.Mollify
import Canon.Lemmas.FloerAnalysis.TR.CokernelVanishing

/-!
# Functionals on test maps

A functional on the continuous maps with compact support in an open connected set that is bounded in
`L^p` and annihilates a Cauchy-Riemann operator on the smooth maps vanishes if it annihilates all
`b v` with a smooth field `b` of compact support and a continuous map `v` that is not zero: near a
point where `v` is not zero the maps `b v` have all directions.

## Main results

* `ScaledHalfPlane.apply_eq_zero_of_smooth`: smooth maps suffice.
* `ScaledHalfPlane.eq_zero_of_annihilates_terms`: the functional vanishes.
-/

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Convolution
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set ℂ}
  {A : ℂ → (ℂ →L[ℝ] E) × E →L[ℝ] E}

/-- A first order operator carries maps with compact support in an open set into such maps. -/
theorem apply_mem_continuousTests (hΩ : IsOpen Ω) (hA : ContinuousOn A Ω) {ξ : ℂ → E}
    (hξ : ContDiff ℝ 1 ξ) (hc : HasCompactSupport ξ) (hs : tsupport ξ ⊆ Ω) :
    (fun z => A z (fderiv ℝ ξ z, ξ z)) ∈ continuousTests E Ω := by
  have h0 (z : ℂ) (hz : z ∉ tsupport ξ) : (fderiv ℝ ξ z, ξ z) = 0 :=
    Prod.ext (fderiv_of_notMem_tsupport ℝ hz) (image_eq_zero_of_notMem_tsupport (f := ξ) hz)
  have hsub : tsupport (fun z => (fderiv ℝ ξ z, ξ z)) ⊆ tsupport ξ :=
    closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) (isClosed_tsupport ξ)
  have hsub' : tsupport (fun z => A z (fderiv ℝ ξ z, ξ z)) ⊆ tsupport ξ :=
    closure_minimal (fun z hz => by_contra fun h => hz ((congrArg (A z) (h0 z h)).trans
      (map_zero _))) (isClosed_tsupport ξ)
  exact ⟨continuous_apply_of_tsupport_subset hΩ hA
    ((hξ.continuous_fderiv one_ne_zero).prodMk hξ.continuous) (hsub.trans hs),
    hc.of_isClosed_subset (isClosed_tsupport _) hsub', hsub'.trans hs⟩

/-- A functional that is bounded in `L^p` and annihilates a first order operator on the smooth maps
with compact support annihilates it on the continuously differentiable ones. -/
theorem apply_eq_zero_of_smooth [FiniteDimensional ℝ E] (hΩ : IsOpen Ω) (hA : ContinuousOn A Ω)
    {p : ℝ≥0} (hp : 1 ≤ p) {C : ℝ} {l : continuousTests E Ω →ₗ[ℝ] ℝ}
    (hl : ∀ f, |l f| ≤ C * (eLpNorm (f : ℂ → E) p volume).toReal)
    (h : ∀ ξ : ℂ → E, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
      ∀ f : continuousTests E Ω, (f : ℂ → E) = (fun z => A z (fderiv ℝ ξ z, ξ z)) → l f = 0)
    {ξ : ℂ → E} (hξ : ContDiff ℝ 1 ξ) (hc : HasCompactSupport ξ) (hs : tsupport ξ ⊆ Ω)
    {f : continuousTests E Ω} (hf : (f : ℂ → E) = fun z => A z (fderiv ℝ ξ z, ξ z)) : l f = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨δ, hδ, hδΩ⟩ := hc.isCompact.exists_cthickening_subset_open hΩ hs
  set K := Metric.cthickening δ (tsupport ξ)
  have hK : IsCompact K := hc.isCompact.cthickening
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ K, ‖A z‖ ≤ M :=
    hK.exists_bound_of_continuousOn (f := A) (hA.mono hδΩ)
  -- smooth maps that tend to the given one with their derivatives
  have hn (n : ℕ) : 0 < δ / (n + 1) := by positivity
  let φ (n : ℕ) : ContDiffBump (0 : ℂ) :=
    ⟨δ / (n + 1) / 2, δ / (n + 1), half_pos (hn n), half_lt_self (hn n)⟩
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  let s (n : ℕ) : ℂ → E := (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] ξ
  have hsm (n : ℕ) : ContDiff ℝ ∞ (s n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
      hξ.continuous.locallyIntegrable
  have hsd (n : ℕ) : fderiv ℝ (s n) = (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ ξ := by
    funext z
    rw [(hc.hasFDerivAt_convolution_right (μ := volume) (lsmul ℝ ℝ)
      (φ n).continuous_normed.locallyIntegrable hξ z).fderiv]
    exact integral_congr_ae (Eventually.of_forall fun t => by ext v; simp)
  have hsK (n : ℕ) : tsupport (s n) ⊆ K := by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_cthickening
    obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset (lsmul ℝ ℝ) hz
    rw [(φ n).support_normed_eq, mem_ball_zero_iff] at ha
    refine Metric.mem_cthickening_of_dist_le _ b δ _ (subset_tsupport ξ hb) ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact ha.le.trans (div_le_self hδ.le (by simp))
  have h1 := LP.tendsto_eLpNorm_normed_convolution_sub hφ (by exact_mod_cast hp) ENNReal.coe_ne_top
    (hξ.continuous.memLp_of_hasCompactSupport (μ := volume) (p := p) hc)
  have h2 := LP.tendsto_eLpNorm_normed_convolution_sub hφ (by exact_mod_cast hp) ENNReal.coe_ne_top
    ((hξ.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (μ := volume) (p := p)
      (hc.fderiv ℝ))
  have hsc (n : ℕ) : HasCompactSupport (s n) := hK.of_isClosed_subset (isClosed_tsupport _) (hsK n)
  let g (n : ℕ) : continuousTests E Ω :=
    ⟨_, apply_mem_continuousTests hΩ hA ((hsm n).of_le (by simp)) (hsc n) ((hsK n).trans hδΩ)⟩
  have hg (n : ℕ) : l (g n) = 0 := h _ (hsm n) (hsc n) ((hsK n).trans hδΩ) (g n) rfl
  have hz (n : ℕ) (z : ℂ) : ‖(f - g n : continuousTests E Ω).1 z‖ ≤
      |M| * ‖‖fderiv ℝ (s n) z - fderiv ℝ ξ z‖ + ‖s n z - ξ z‖‖ := by
    have h0 : (f - g n : continuousTests E Ω).1 z =
        A z (fderiv ℝ ξ z - fderiv ℝ (s n) z, ξ z - s n z) := by
      rw [Submodule.coe_sub, Pi.sub_apply, hf, ← Prod.mk_sub_mk, map_sub]
    rw [h0, Real.norm_of_nonneg (by positivity), norm_sub_rev (fderiv ℝ (s n) z),
      norm_sub_rev (s n z)]
    by_cases hzK : z ∈ K
    · exact (A z).le_of_opNorm_le_of_le ((hM z hzK).trans (le_abs_self M))
        (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
    · have hz' : z ∉ tsupport ξ := fun h => hzK (Metric.self_subset_cthickening _ h)
      have hz'' : z ∉ tsupport (s n) := fun h => hzK (hsK n h)
      rw [fderiv_of_notMem_tsupport ℝ hz', fderiv_of_notMem_tsupport ℝ hz'',
        image_eq_zero_of_notMem_tsupport hz', image_eq_zero_of_notMem_tsupport hz'', sub_zero,
        sub_zero, Prod.mk_zero_zero, map_zero, norm_zero]
      positivity
  have hle (n : ℕ) : eLpNorm (f - g n : continuousTests E Ω).1 p volume ≤ ENNReal.ofReal |M| *
      (eLpNorm (((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ ξ) - fderiv ℝ ξ) p volume +
        eLpNorm (s n - ξ) p volume) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall (hz n)) p).trans ?_
    gcongr
    refine (eLpNorm_add_le (((hsm n).continuous_fderiv (by simp)).sub
      (hξ.continuous_fderiv one_ne_zero)).norm.aestronglyMeasurable
      ((hsm n).continuous.sub hξ.continuous).norm.aestronglyMeasurable
      (by exact_mod_cast hp)).trans_eq ?_
    rw [← hsd, eLpNorm_norm, eLpNorm_norm]
  have h3 : Tendsto (fun n => eLpNorm (f - g n : continuousTests E Ω).1 p volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
    simpa using ENNReal.Tendsto.const_mul (h2.add h1) (Or.inr ENNReal.ofReal_ne_top)
  have h4 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3).const_mul C
  rw [ENNReal.toReal_zero, mul_zero] at h4
  refine abs_nonpos_iff.1 (ge_of_tendsto' h4 fun n => ?_)
  rw [← sub_zero (l f), ← hg n, ← map_sub]
  exact hl _

variable {d : ℕ} {B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} {C : ℝ}

/-- A functional on test maps that annihilates a Cauchy-Riemann operator, and the images of a
continuous map that is not zero under the terms of order zero with compact support, vanishes. -/
theorem eq_zero_of_annihilates_terms {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hB : ContinuousOn B Ω) {p : ℝ≥0} (hp : 2 ≤ p) (hC : 0 ≤ C)
    {l : continuousTests (Fin d → ℂ) Ω →ₗ[ℝ] ℝ}
    (hl : ∀ f, |l f| ≤ C * (eLpNorm (f : ℂ → Fin d → ℂ) p volume).toReal)
    (hker : ∀ ξ : ℂ → Fin d → ℂ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
      ∀ f : continuousTests (Fin d → ℂ) Ω, (∀ z, (f : ℂ → Fin d → ℂ) z =
        fderiv ℝ ξ z 1 + Complex.I • fderiv ℝ ξ z Complex.I + B z (ξ z)) → l f = 0)
    {v : ℂ → Fin d → ℂ} (hv : ContinuousOn v Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hvz₀ : v z₀ ≠ 0)
    (hb : ∀ b : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
      tsupport b ⊆ Ω → ∀ f : continuousTests (Fin d → ℂ) Ω,
        (f : ℂ → Fin d → ℂ) = (fun z => b z (v z)) → l f = 0) : l = 0 := by
  let A (z : ℂ) : (ℂ →L[ℝ] Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
    (ContinuousLinearMap.apply ℝ (Fin d → ℂ) (1 : ℂ) +
      Complex.I • ContinuousLinearMap.apply ℝ (Fin d → ℂ) Complex.I).coprod (B z)
  have hA : ContinuousOn A Ω := continuousOn_clm_apply.2 fun x =>
    continuousOn_const.add (hB.clm_apply continuousOn_const)
  refine eq_zero_on_continuousTests (a := fun _ => Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ))
    hΩ hΩc contDiffOn_const (fun z _ x => by simp [smul_smul]) hB hp hC hl
    (fun ξ hξ hξc hξs g hg => apply_eq_zero_of_smooth hΩ hA (one_le_two.trans hp) hl
      (fun ξ hξ hξc hξs g hg => hker ξ hξ hξc hξs g (congrFun hg)) hξ hξc hξs (funext hg))
    ⟨Ω ∩ v ⁻¹' {0}ᶜ, hv.isOpen_inter_preimage hΩ isOpen_compl_singleton, ⟨z₀, hz₀, hvz₀⟩,
      inter_subset_left, fun z hz e => ?_⟩
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hz.2
  have hc : ContinuousOn (fun y => φ (v y) • e) Ω :=
    (φ.continuous.comp_continuousOn hv).smul continuousOn_const
  refine ⟨fun y => φ (v y) • e, hc.continuousAt (hΩ.mem_nhds hz.1), by simp [hφ], fun W hW => ?_⟩
  obtain ⟨β, hβs, hβc, hβ, hβr, hβz⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (inter_mem hW (hΩ.mem_nhds hz.1))
  have hs : tsupport (fun y => β y • φ (v y) • e) ⊆ W ∩ Ω :=
    (tsupport_smul_subset_left _ _).trans hβs
  refine ⟨β, fun y => (hβr (mem_range_self y)).1, hβz ▸ one_pos,
    continuous_of_tsupport fun y hy => hβ.continuous.continuousAt.smul
      (hc.continuousAt (hΩ.mem_nhds (hs hy).2)), hβc.smul_right, hs.trans inter_subset_left,
    fun g hg => ?_⟩
  let b (y : ℂ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ := β y • φ.smulRight e
  have hbβ : tsupport b ⊆ tsupport β := closure_mono fun y hy h =>
    hy (ContinuousLinearMap.ext fun x => by simp [b, show β y = 0 from h])
  exact hb b (hβ.smul contDiff_const) (hβc.isCompact.of_isClosed_subset (isClosed_tsupport b) hbβ)
    (hbβ.trans (hβs.trans inter_subset_right)) g hg

end ScaledHalfPlane

end
