/-
Small pushes move a compact piece of a closed side of a drawn curve to the open side.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CarriedPush

/-!
# Pushes to a side

Along a push a differentiable function moves at the rate of its derivative on the field, uniformly
near a point.  So where the field is radial against a drawn round rim, small pushes of one sign
increase the distance from the centre, and they carry a compact set on the closed outer side into
the open side.

## Main results

* `FloerTheory.AbsoluteGrading.tendsto_pushQuotient`: the rate.
* `FloerTheory.AbsoluteGrading.eventually_norm_lt_push`: the distance grows.
* `FloerTheory.AbsoluteGrading.eventually_mapsTo_push`: a compact set moves to the open side.
-/

noncomputable section

open Set Filter Complex FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField HeegaardFloer
open scoped Manifold ContDiff Topology ComplexConjugate

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {Φ : ℝ → S → S} {V : S → ℂ} {ψ : S → ℂ} {p : S}

/-- **The rate of a function along a push**, uniformly near a point. -/
theorem tendsto_pushQuotient (hΦ : IsPush Φ V) (hψ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ p)
    {w : ℂ} (hw : w = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ p : ℂ →L[ℝ] ℂ) (V p)) :
    Tendsto (fun z : ℝ × S => z.1⁻¹ • (ψ (Φ z.1 z.2) - ψ z.2)) ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 p) (𝓝 w) := by
  set χ := chartAt ℂ p
  have hpχ : p ∈ χ.source := mem_chart_source ℂ p
  have hχ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  set g : ℂ → ℂ := ψ ∘ χ.symm
  have hg : ContDiffAt ℝ 1 g (χ p) := by
    obtain ⟨-, e⟩ := contMDiffAt_iff.1 hψ
    simpa [g, χ, Function.comp_def, contDiffWithinAt_univ, chartAt_self_eq] using e
  have hD : fderiv ℝ g (χ p) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ p : ℂ →L[ℝ] ℂ) := by
    rw [(hψ.mdifferentiableAt (by simp)).mfderiv]
    simp [g, χ, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  obtain ⟨U, H, hU, h0U, hUs, hH, hHe, hH0⟩ := hΦ.exists_quotient χ hχ
  set l := (𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 p
  have hl : l ≤ 𝓝 ((0 : ℝ), p) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  have hU0 : U ∈ 𝓝 ((0 : ℝ), p) := hU.mem_nhds (h0U p hpχ)
  have hx : Tendsto (fun z : ℝ × S => χ z.2) l (𝓝 (χ p)) :=
    ((χ.continuousAt hpχ).tendsto.comp (continuous_snd.tendsto ((0 : ℝ), p))).mono_left hl
  have hv : Tendsto H l (𝓝 (V p)) := by
    have := (hH.continuousAt hU0).tendsto.mono_left hl
    rwa [(hH0 p hpχ).trans (component_chartAt V p)] at this
  have h := tendsto_segmentQuotient hg hx hv
    ((continuous_fst.tendsto ((0 : ℝ), p)).mono_left hl)
  have hwD : fderiv ℝ g (χ p) (V p) = w :=
    (congrArg (fun L : ℂ →L[ℝ] ℂ => L (V p)) hD).trans hw.symm
  rw [hwD] at h
  refine h.congr' ?_
  filter_upwards [hl hU0, tendsto_fst.eventually self_mem_nhdsWithin] with z hz (hz0 : z.1 ≠ 0)
  obtain ⟨h1, h2⟩ := hUs z hz
  rw [if_neg hz0, ← hHe z hz, add_sub_cancel]
  simp [g, χ.left_inv h1, χ.left_inv h2]

/-- **The distance grows**: where the field is radial against a circle about `c`, small pushes of
the sign of the rate increase the distance from `c`, at all points near. -/
theorem eventually_norm_lt_push (hΦ : IsPush Φ V) (hψ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ p)
    {c w : ℂ} (hw : w = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ p : ℂ →L[ℝ] ℂ) (V p)) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), p), 0 < z.1 * (conj (ψ p - c) * w).re →
      ‖ψ z.2 - c‖ < ‖ψ (Φ z.1 z.2) - c‖ := by
  set ρ := (conj (ψ p - c) * w).re with hρd
  by_cases hρ : ρ = 0
  · exact Eventually.of_forall fun z h => absurd h (by rw [hρ, mul_zero]; exact lt_irrefl 0)
  have hlim : Tendsto (fun z : ℝ × S => ρ * (conj (ψ z.2 - c) *
      (z.1⁻¹ • (ψ (Φ z.1 z.2) - ψ z.2))).re) ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 p) (𝓝 (ρ * ρ)) := by
    have h1 : Tendsto (fun z : ℝ × S => conj (ψ z.2 - c)) ((𝓝[≠] (0 : ℝ)) ×ˢ 𝓝 p)
        (𝓝 (conj (ψ p - c))) :=
      (((Complex.continuous_conj.continuousAt).comp
        (hψ.continuousAt.sub continuousAt_const)).tendsto).comp tendsto_snd
    exact ((Complex.continuous_re.tendsto _).comp
      (h1.mul (tendsto_pushQuotient hΦ hψ hw))).const_mul ρ
  have hev := hlim.eventually_const_lt (mul_self_pos.2 hρ)
  rw [nhds_prod_eq]
  rw [eventually_prod_iff] at hev ⊢
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev
  refine ⟨fun u => u ≠ 0 → P u, eventually_nhdsWithin_iff.1 hP, Q, hQ, fun {u} hu {x} hx hpos => ?_⟩
  have hu0 : u ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have h := hPQ (hu hu0) hx
  simp only [Complex.real_smul] at h
  set D := ψ (Φ u x) - ψ x
  have e : (conj (ψ x - c) * D).re = u * (conj (ψ x - c) * (((u⁻¹ : ℝ) : ℂ) * D)).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    have hu' : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu0
    rw [ofReal_inv]
    field_simp
  have hgrow : 0 < (conj (ψ x - c) * D).re := by
    rw [e]
    nlinarith [mul_pos hpos h, mul_self_pos.2 hρ]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    show ψ (Φ u x) - c = (ψ x - c) + D by simp only [D]; ring, Complex.normSq_add]
  have hre : ((ψ x - c) * conj D).re = (conj (ψ x - c) * D).re := by
    rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
  nlinarith [Complex.normSq_nonneg D]

/-- **A compact set moves to the open side**: each of its points is in the open set, or is drawn
on or outside a round rim, beyond which all drawn points are in it, with the field radial there. -/
theorem eventually_mapsTo_push (hΦ : IsPush Φ V) {O U K : Set S} (hO : IsOpen O) (hU : IsOpen U)
    (hψ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ U) {c : ℂ} {r σ : ℝ}
    (hout : ∀ x ∈ U, r < ‖ψ x - c‖ → x ∈ O) (hK : IsCompact K)
    (h : ∀ x ∈ K, x ∈ O ∨ (x ∈ U ∧ (∀ᶠ y in 𝓝 x, y ∈ K → r ≤ ‖ψ y - c‖) ∧ ∃ w : ℂ,
      w = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ x : ℂ →L[ℝ] ℂ) (V x) ∧
        0 < σ * (conj (ψ x - c) * w).re)) :
    ∀ᶠ u in 𝓝 (0 : ℝ), 0 < u * σ → ∀ x ∈ K, Φ u x ∈ O := by
  suffices ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ K, x ∈ K → 0 < u * σ → Φ u x ∈ O from
    this.mono fun u hu hpos x hx => hu x hx hx hpos
  refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
  have hc : ContinuousAt (fun z : ℝ × S => Φ z.1 z.2) (0, x) := hΦ.continuous.continuousAt
  rcases h x hx with hxO | ⟨hxU, hnear, w, hw, hpos⟩
  · filter_upwards [hc.eventually_mem
      (hO.mem_nhds (show Φ 0 x ∈ O by rwa [hΦ.apply_zero]))] with z hz _ _
    exact hz
  filter_upwards [hc.eventually_mem (hU.mem_nhds (show Φ 0 x ∈ U by rwa [hΦ.apply_zero])),
    (continuous_snd.tendsto ((0 : ℝ), x)).eventually hnear,
    eventually_norm_lt_push (c := c) hΦ (hψ.contMDiffAt (hU.mem_nhds hxU)) hw]
    with z h1 h2 h3 hzK hz
  refine hout _ h1 ((h2 hzK).trans_lt (h3 ?_))
  have hσ : σ ≠ 0 := right_ne_zero_of_mul hz.ne'
  rw [show z.1 * (conj (ψ x - c) * w).re =
    z.1 * σ * (σ * (conj (ψ x - c) * w).re) / (σ * σ) by field_simp]
  exact div_pos (mul_pos hz hpos) (mul_self_pos.2 hσ)

end FloerTheory.AbsoluteGrading

end
