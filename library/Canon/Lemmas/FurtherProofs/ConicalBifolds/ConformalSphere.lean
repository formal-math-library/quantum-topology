/-
Conformal maps of the sphere which fix three points.
-/
import Canon.Lemmas.FurtherProofs.WebHomology.VertexSphere

/-!
# Conformal maps of the sphere

A conformal map of the sphere which fixes three points is the identity or a reflection.  At the
three points it need only be continuous.

## Main results

* `FoamBifolds.eq_self_of_injective`: injective entire functions which fix two points.
* `FoamBifolds.eq_or_eq_mirror`
-/

open scoped ContDiff Topology RealInnerProductSpace ComplexConjugate
open Set Filter Function InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.WebAtlas
open FurtherProofs.WebHomology
open FurtherProofs.TightWeb (tip)

noncomputable section

namespace FoamBifolds

/-- An injective map of the plane which fixes two points, is holomorphic off them and goes to
infinity at infinity is the identity. -/
theorem eq_self_of_injective {f : ℂ → ℂ} (hc : Continuous f) (hi : Injective f) (h0 : f 0 = 0)
    (h1 : f Complex.I = Complex.I) (hinf : Tendsto f (cocompact ℂ) (cocompact ℂ))
    (hd : DifferentiableOn ℂ f {0, Complex.I}ᶜ) (z : ℂ) : f z = z := by
  have hf : Differentiable ℂ f := fun w => by
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      hc.continuousAt).differentiableAt
    have h2 : ({0, Complex.I} \ {w} : Set ℂ)ᶜ ∈ 𝓝 w :=
      (Set.toFinite _).isClosed.isOpen_compl.mem_nhds (by simp)
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [h2] with u hu huw
    exact hd.differentiableAt ((Set.toFinite _).isClosed.isOpen_compl.mem_nhds fun h => hu ⟨h, huw⟩)
  have hne (w : ℂ) (hw : w ≠ 0) : f w ≠ 0 := fun h => hw (hi (h.trans h0.symm))
  -- the quotient of the variable by the function
  let k : ℂ → ℂ := fun w => (dslope f 0 w)⁻¹
  have hk0 (w : ℂ) (hw : w ≠ 0) : k w = w * (f w)⁻¹ := by
    simp [k, dslope_of_ne f hw, slope_def_field, h0]
    field_simp
  have hk : Differentiable ℂ k := by
    have h2 : Differentiable ℂ (dslope f 0) :=
      differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn)
    refine h2.inv fun w => ?_
    obtain rfl | hw := eq_or_ne w 0
    · rw [dslope_same]
      exact StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_univ hf.differentiableOn
        hi.injOn (mem_univ 0)
    · simp [dslope_of_ne f hw, slope_def_field, h0, hne w hw, hw]
  let g : ℂ → ℂ := fun w => (f w⁻¹)⁻¹
  have hg0 : g 0 = 0 := by simp [g, h0]
  rw [← Metric.cobounded_eq_cocompact] at hinf
  have hg : AnalyticAt ℂ g 0 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_iff_punctured_nhds.2 ?_)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact ((hf _).comp w (differentiableAt_inv hw)).inv (hne _ (inv_ne_zero hw))
    · rw [hg0]
      exact tendsto_inv₀_cobounded.comp (hinf.comp tendsto_inv₀_nhdsNE_zero)
  have h3 : Tendsto k (cocompact ℂ) (𝓝 (deriv g 0)) := by
    rw [← Metric.cobounded_eq_cocompact]
    refine (hg.differentiableAt.hasDerivAt.tendsto_slope.comp
      tendsto_inv₀_cobounded').congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded 0] with w hw
    simp [hk0 w hw, slope_def_field, h0, g, div_eq_mul_inv, mul_comm]
  have h4 (w : ℂ) : k w = deriv g 0 := hk.apply_eq_of_tendsto_cocompact w h3
  obtain rfl | hz := eq_or_ne z 0
  · exact h0
  have h5 := (h4 z).trans (h4 Complex.I).symm
  rw [hk0 z hz, hk0 _ Complex.I_ne_zero, h1, mul_inv_cancel₀ Complex.I_ne_zero] at h5
  exact (eq_of_div_eq_one h5).symm

/-- **Conformal maps of the sphere which fix three points.**  The map `c` carries rays to rays at
the same distance, it is continuous and injective, and off three rays which it fixes it is smooth
and stretches the tangent vectors of a sphere at a point equally.  Then it is the identity or the
reflection which fixes the three rays. -/
theorem eq_or_eq_mirror {c : Space → Space} (hc : Continuous c) (hi : Function.Injective c)
    (hr : ∀ (r : ℝ) (x : Space), 0 ≤ r → c (r • x) = r • c x) (hn : ∀ x, ‖c x‖ = ‖x‖)
    (hd : ∀ i, c (modelDirections i) = modelDirections i)
    (hs : ∀ x, x ∉ rays modelDirections → ContDiffAt ℝ ∞ c x ∧
      ∃ k : ℝ, 0 < k ∧ ∀ w, ⟪x, w⟫ = 0 → ‖fderiv ℝ c x w‖ = k * ‖w‖) :
    (∀ x, c x = x) ∨ ∀ x, c x = pt (x 0) (-x 1) (x 2) := by
  -- the map of the stereographic coordinate
  let f : ℂ → ℂ := fun z => toPlane (c (ofPlane z))
  have d0 : ofPlane Complex.I = modelDirections 0 := coord_ext fun k => by
    fin_cases k <;> simp [modelDirections, ofPlane]
    norm_num
  have d1 : ofPlane 0 = modelDirections 1 := coord_ext fun k => by
    fin_cases k <;> simp [modelDirections, ofPlane]
  have hpole (x : Space) (hx : ‖x‖ = 1) (h : x ≠ modelDirections 2) : 0 < ‖x‖ + x 0 := by
    by_contra! h1
    have h2 := norm_sq_eq x
    rw [hx, sq3] at h2
    rw [hx] at h1
    have h3 : x 0 = -1 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    refine h (coord_ext fun k => ?_)
    fin_cases k
    · simp [modelDirections, h3]
    · simp [modelDirections]
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    · simp [modelDirections]
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have h2 (z : ℂ) : ofPlane z ≠ modelDirections 2 := fun h => by
    have h3 := congrArg (fun x : Space => x 0) h
    have h4 := one_add_normSq_pos z
    simp [ofPlane, modelDirections] at h3
    field_simp at h3
    linarith
  have hpos (z : ℂ) : 0 < ‖c (ofPlane z)‖ + c (ofPlane z) 0 :=
    hpole _ ((hn _).trans (norm_ofPlane z)) fun h => h2 z (hi (h.trans (hd 2).symm))
  have hf (z : ℂ) : ofPlane (f z) = c (ofPlane z) := by
    have h4 := norm_smul_ofPlane_toPlane (hpos z)
    rwa [hn, norm_ofPlane, one_smul] at h4
  have hfi : Injective f := fun z w h => ofPlane_injective (hi (by rw [← hf, h, hf]))
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (f := fun z => c (ofPlane z)) (contDiffAt_toPlane (hpos z)).continuousAt
      (hc.comp contDiff_ofPlane.continuous).continuousAt
  have hf0 : f 0 = 0 := ofPlane_injective (by rw [hf, d1, hd])
  have hf1 : f Complex.I = Complex.I := ofPlane_injective (by rw [hf, d0, hd])
  have hinf : Tendsto f (cocompact ℂ) (cocompact ℂ) := by
    have h3 : Tendsto ofPlane (cocompact ℂ) (𝓝 (modelDirections 2)) := by
      have h4 : modelDirections 2 = -tip 0 := coord_ext fun k => by
        fin_cases k <;> simp [modelDirections, tip]
      have h5 (z : ℂ) : dist (ofPlane z) (-tip 0) = 2 / dist (planeIsometry z) (-tip 0) := by
        rw [ofPlane_eq_inversion, EuclideanGeometry.dist_inversion_center, Real.sq_sqrt zero_le_two]
      rw [h4, tendsto_iff_dist_tendsto_zero]
      simp only [h5]
      refine tendsto_const_nhds.div_atTop
        (tendsto_atTop_mono (fun z => ?_) (tendsto_norm_cocompact_atTop (E := ℂ)))
      refine (sq_le_sq₀ (norm_nonneg z) dist_nonneg).1 ?_
      rw [dist_planeIsometry_sq, Complex.normSq_eq_norm_sq]
      linarith
    have h4 := (hc.tendsto _).comp h3
    rw [hd] at h4
    refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
    filter_upwards [h4 ((hK.image contDiff_ofPlane.continuous).isClosed.isOpen_compl.mem_nhds
      (by rintro ⟨z, -, h⟩; exact h2 z h))] with z hz hzK using hz ⟨_, hzK, hf z⟩
  have hU : IsPreconnected ({0, Complex.I}ᶜ : Set ℂ) :=
    ((Set.toFinite _).countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hUo : IsOpen ({0, Complex.I}ᶜ : Set ℂ) := (Set.toFinite _).isClosed.isOpen_compl
  have hfs (z : ℂ) (hz : z ∈ ({0, Complex.I}ᶜ : Set ℂ)) :
      ContDiffAt ℝ 1 f z ∧ ConformalAt f z := by
    have h3 : ofPlane z ∉ rays modelDirections := by
      rintro ⟨i, t, ht, h⟩
      have h4 := congrArg norm h
      rw [norm_ofPlane, norm_smul, norm_modelDirections, mul_one, Real.norm_of_nonneg ht] at h4
      rw [← h4, one_smul] at h
      fin_cases i
      · exact hz (.inr (ofPlane_injective (h.trans d0.symm)))
      · exact hz (.inl (ofPlane_injective (h.trans d1.symm)))
      · exact h2 z h
    obtain ⟨h4, k, hk, hkw⟩ := hs _ h3
    have h5 : ContDiffAt ℝ ∞ f z := ContDiffAt.comp (f := fun z => c (ofPlane z)) z
      (contDiffAt_toPlane (hpos z)) (h4.comp z contDiff_ofPlane.contDiffAt)
    refine ⟨h5.of_le (by simp), conformalAt_iff_isConformalMap_fderiv.2 ?_⟩
    have hσ (y : ℂ) := (contDiff_ofPlane.differentiable (by simp) y).hasFDerivAt
    have h6 := ((hσ (f z)).comp z (h5.differentiableAt (by simp)).hasFDerivAt).unique
      (((h4.differentiableAt (by simp)).hasFDerivAt.comp z (hσ z)).congr_of_eventuallyEq
        (.of_forall hf))
    have h7 := one_add_normSq_pos (f z)
    have h8 := one_add_normSq_pos z
    let r := k * (1 + Complex.normSq (f z)) / (1 + Complex.normSq z)
    have hr0 : 0 < r := by positivity
    have h9 (w : ℂ) : ‖fderiv ℝ f z w‖ = r * ‖w‖ := by
      have h10 : 2 / (1 + Complex.normSq (f z)) * ‖fderiv ℝ f z w‖ =
          k * (2 / (1 + Complex.normSq z) * ‖w‖) := by
        rw [← norm_fderiv_ofPlane, ← norm_fderiv_ofPlane z, ← hkw _ (inner_fderiv_ofPlane z w)]
        exact congrArg norm (DFunLike.congr_fun h6 w)
      simp only [r]
      field_simp at h10 ⊢
      linear_combination h10
    refine ⟨r, hr0.ne', ⟨r⁻¹ • (fderiv ℝ f z).toLinearMap, fun w => ?_⟩, ?_⟩
    · simp [h9, abs_of_pos hr0, hr0.ne']
    · ext
      simp [hr0.ne']
  have key (T : Space → Space) (hT : ∀ (r : ℝ) (x : Space), 0 ≤ r → T (r • x) = r • T x)
      (hT2 : T (modelDirections 2) = modelDirections 2)
      (h : ∀ z, ofPlane (f z) = T (ofPlane z)) (x : Space) : c x = T x := by
    obtain rfl | hx := eq_or_ne x 0
    · simpa [(by simpa using hn 0 : c 0 = 0)] using (hT 0 0 le_rfl).symm
    have hx0 := norm_pos_iff.2 hx
    have h4 : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
    have h5 : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
    rw [h4, hr _ _ hx0.le, hT _ _ hx0.le]
    congr 1
    obtain h6 | h6 := eq_or_ne (‖x‖⁻¹ • x) (modelDirections 2)
    · rw [h6, hd, hT2]
    · have h7 := norm_smul_ofPlane_toPlane (hpole _ h5 h6)
      rw [h5, one_smul] at h7
      rw [← h7, ← hf, h]
  obtain h3 | h3 := Complex.differentiableOn_or_of_conformalAt hUo hU
    (fun z hz => (hfs z hz).1.contDiffWithinAt) fun z hz => (hfs z hz).2
  · refine .inl (key id (fun _ _ _ => rfl) rfl fun z => ?_)
    rw [eq_self_of_injective hfc hfi hf0 hf1 hinf h3, id]
  · refine .inr (key _ (fun r x _ => coord_ext fun k => ?_) (coord_ext fun k => ?_) fun z => ?_)
    · fin_cases k <;> simp
    · fin_cases k <;> simp [modelDirections]
    · let e : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)
      have h4 := eq_self_of_injective (f := e ∘ f) (e.continuous.comp hfc) (e.injective.comp hfi)
        (by simp [e, hf0]) (by simp [e, hf1]) (e.isClosedEmbedding.tendsto_cocompact.comp hinf)
        h3.neg z
      have h5 : f z = -conj z := by simpa [e] using congrArg (fun w => -conj w) h4
      rw [h5]
      refine coord_ext fun k => ?_
      fin_cases k <;> simp [ofPlane]

end FoamBifolds
