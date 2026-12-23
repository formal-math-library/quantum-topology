/-
The speed of a family of maps that are translates of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.KernelMotion
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.CurveCharts

/-!
# Translates of a twisted curve

Let maps on deformed sources be, over each point of the strip, translates of a twisted curve up to
less than the time.  As for curves, the translation is then differentiable, the velocity of the
values is the derivative of the curve in the strip applied to the velocity of the deformed
projection corrected by the translation, the heights at east infinity move against the translation,
and with no translation the unfoldings at the branch points stand still.

## Main results

* `BorderedFloer.Isotopy.exists_shift_speed`: the translation is differentiable.
* `BorderedFloer.Isotopy.velocity_eq`: the velocities.
* `BorderedFloer.Isotopy.unfolding_eq_zero_of_still`: with no translation the unfoldings stand
  still.
* `BorderedFloer.Isotopy.shift_add_eq_zero`: the heights move against the translation.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Asymptotics HeegaardFloer StripCover EuclideanHalfSpace DiscBranchedCover

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
  {V : Set H.Surface} {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {ι κ : Type} [Fintype κ] (D : DeformationData v ι κ)
  {U : ℝ → X → H.Surface} {b : ℝ → D.Parameter} {τ : ℝ → ℝ} {q : D.Parameter}

omit [BorderedRiemannSurface X] in
/-- Inside, the surface projection is smooth in the charts of the source. -/
theorem IsSimpleCurve.contMDiffAt_param (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} (he : e ∈ atlas (EuclideanHalfSpace 2) X)
    {z : ℂ} (hz : 0 < z.im) (hze : ofComplex z ∈ e.target) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (u ∘ param e) z := by
  have ho : {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} ∈ 𝓝 z :=
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_preimage_target e)).mem_nhds ⟨hz, hze⟩
  obtain ⟨h1, h2, -⟩ := h.holomorphic e he
  have h3 := (((h2.analyticAt ho).contDiffAt (n := ∞)).restrict_scalars ℝ).contMDiffAt
  have h4 := (H.twist.contMDiff_inv (v (param e z), H.twist (v (param e z)) (u (param e z)))).comp
    z (h3.prodMk (h1.contMDiffAt ho))
  exact h4.congr_of_eventuallyEq (.of_forall fun a => (H.twist.inv_toFun _ _).symm)

variable (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (h : IsSimpleCurve H J x y ρs Pm Pp E u v)

include hJ h in
/-- In a chart over the strip the surface reading of the curve is smooth inside. -/
theorem contDiffAt_reading {c : StripChart v} (hc : Disjoint c.source (Pm ∪ Pp)) {r : X}
    (hr : r ∈ c.source) (hrb : r ∉ (𝓡∂ 2).boundary X) {ψ : OpenPartialHomeomorph H.Surface ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) (hψr : u r ∈ ψ.source) :
    ContDiffAt ℝ ∞ (fun z => ψ (u (c.invFun z))) (c.toFun r) := by
  have hre : (c.toFun r).re ∈ Ioo (0 : ℝ) 1 :=
    not_not.1 fun h' => hrb ((c.mem_boundary_iff r hr).2 h')
  have hrE : r ∉ E := fun hE => hrb (h.punctures.2.1 (Or.inr hE))
  have hmem : c.target ∩ c.invFun ⁻¹' Eᶜ ∈ 𝓝 (c.toFun r) := by
    have ht : c.target ∈ 𝓝 (c.toFun r) := by
      rw [c.target_eq]
      exact mem_of_superset ((c.open_region.inter isOpen_openStrip).mem_nhds
        ⟨(c.target_eq.subset (c.map_source' hr)).1, hre⟩)
        (inter_subset_inter_right _ openStrip_subset_closedStrip)
    refine inter_mem ht ((c.continuousOn_invFun.continuousAt ht).preimage_mem_nhds
      ((h.punctures.1.subset subset_union_right).isClosed.isOpen_compl.mem_nhds ?_))
    rw [show c.invFun (c.toFun r) = r from c.left_inv' hr]
    exact hrE
  have h1 := ((h.contMDiffOn_surface_stripChart hJ c hc).contMDiffAt hmem)
  exact contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas hψ
    (by simpa [show c.invFun (c.toFun r) = r from c.left_inv' hr] using hψr)).comp _ h1)

variable [Fintype ι] (hb : HasDerivAt b q 0) (hb0 : b 0 = 0) (hτ0 : τ 0 = 0)
  (hmove : ∀ c : StripChart v, Disjoint c.source (Pm ∪ Pp) → EqOn c.toFun v c.source →
    ∀ r ∈ c.source, r ∉ (𝓡∂ 2).boundary X →
      ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, u r ∈ φ.source →
        (fun s => φ (U s r) - φ (u (c.invFun (D.deform (b s) r + τ s * Complex.I)))) =o[𝓝 0]
          fun s : ℝ => s)
  {c : StripChart v} (hc : Disjoint c.source (Pm ∪ Pp)) (hcv : EqOn c.toFun v c.source)
  {r : X} (hr : r ∈ c.source) (hrb : r ∉ (𝓡∂ 2).boundary X)
  {ψ : OpenPartialHomeomorph H.Surface ℂ} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
  (hψr : u r ∈ ψ.source) {a : ℂ} (ha : HasDerivAt (fun s => ψ (U s r)) a 0)

include hJ h hb hb0 hτ0 hmove hc hcv hr hrb hψ hψr ha

/-- **The translation is differentiable.** -/
theorem exists_shift_speed (hτ : ContinuousAt τ 0)
    (hI : fderiv ℝ (fun z => ψ (u (c.invFun z))) (v r) Complex.I ≠ 0) :
    ∃ θ, HasDerivAt τ θ 0 := by
  have hf := contDiffAt_reading hJ h hc hr hrb hψ hψr
  rw [hcv hr] at hf
  have h0 : D.deform (b 0) r = v r := by rw [hb0, D.deform_zero]
  refine exists_hasDerivAt_of_comp_shift (p := fun s => D.deform (b s) r)
    (by rw [h0]; exact hf.hasStrictFDerivAt (by simp)) hI (hasDerivAt_deform D hb r) hτ hτ0
    (hasDerivAt_of_isLittleO_sub (hmove c hc hcv r hr hrb ψ hψ hψr) ha) ?_
  exact Eventually.of_forall fun s => rfl

/-- **The velocity of the values.** -/
theorem velocity_eq {θ : ℝ} (hθ : HasDerivAt τ θ 0) :
    a = fderiv ℝ (fun z => ψ (u (c.invFun z))) (v r)
      (D.deform q r - v r + θ * Complex.I) := by
  have hf := contDiffAt_reading hJ h hc hr hrb hψ hψr
  rw [hcv hr] at hf
  have h0 : D.deform (b 0) r = v r := by rw [hb0, D.deform_zero]
  refine eq_of_comp_shift (p := fun s => D.deform (b s) r)
    (by rw [h0]; exact (hf.differentiableAt (by simp)).hasFDerivAt) (hasDerivAt_deform D hb r) hθ
    hτ0 (hasDerivAt_of_isLittleO_sub (hmove c hc hcv r hr hrb ψ hψ hψr) ha) ?_
  exact Eventually.of_forall fun s => rfl

section Still

omit c hc hcv r hr hrb ψ hψ hψr a ha

omit [Fintype κ] [Fintype ι] hJ hb hb0 hτ0 hmove in
/-- About a point inside other than the centres of the discs the projection is a chart. -/
theorem exists_chart_of_ne_centre {r : X} (hrb : r ∉ (𝓡∂ 2).boundary X)
    (hne : ∀ j, r ∈ (D.disc j).source → D.disc j r ≠ 0) :
    ∃ c : StripChart v, r ∈ c.source ∧ Disjoint c.source (Pm ∪ Pp) ∧
      EqOn c.toFun v c.source := by
  have hrP : r ∉ Pm ∪ Pp := fun h' => hrb (h.isStripMap.subset_boundary h')
  set e := chartAt (EuclideanHalfSpace 2) r
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ r
  have hre : r ∈ e.source := mem_chart_source _ r
  have hz : 0 < (coord e r).im :=
    (coord_im_nonneg e r).lt_of_ne' fun h0 => hrb ((coord_im_eq_zero_iff he hre).1 h0)
  have hd : deriv (fun w => v (param e w)) (coord e r) ≠ 0 := fun h0 => by
    obtain ⟨j, hj, hj0⟩ := D.critical e he _ hz (coord_mem_half e hre).2 h0
    rw [param_coord e hre] at hj hj0
    exact hne j hj hj0
  obtain ⟨N, hN, hinj⟩ :=
    h.isStripMap.exists_injOn_nhds_of_deriv_ne_zero he hz (coord_mem_half e hre).2 hd
  rw [param_coord e hre] at hN
  obtain ⟨c, h1, -, h3, h4, -⟩ := h.isStripMap.exists_chart_of_injOn hrP hN hinj univ_mem
  exact ⟨c, h1, h3, h4⟩

/-- **No translation, no unfolding.**  If the translation stands still, bounded velocities near a
branch point at which the curve is immersed leave its coefficients at zero. -/
theorem unfolding_eq_zero_of_still (hθ : HasDerivAt τ 0 0) {i : ι}
    (himm : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ (D.disc i).symm) 0))
    {ψ : OpenPartialHomeomorph H.Surface ℂ} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hψ0 : u ((D.disc i).symm 0) ∈ ψ.source) {C : ℝ}
    (hvel : ∀ᶠ φ in 𝓝[≠] (0 : ℂ), ∃ a, ‖a‖ ≤ C ∧
      HasDerivAt (fun s => ψ (U s ((D.disc i).symm φ))) a 0) :
    q.1 i = 0 := by
  set T := D.disc i
  set G : ℂ → ℂ := fun φ => ψ (u (T.symm φ))
  have h0 : (0 : ℂ) ∈ T.target :=
    D.closedBall_subset i (mem_closedBall_self (D.cut i).rOut_pos.le)
  have hq0 : T.symm 0 ∈ T.source := T.map_target h0
  obtain ⟨e, he, z₁, hz₁, ht, hp, -, hχ, -, hev⟩ :=
    IsPerturbation.exists_disc_change (H := H.1) (D := D) i (mem_ball_self (D.cut i).rIn_pos)
  have hsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (u ∘ T.symm) 0 := by
    have h1 := h.contMDiffAt_param he hz₁ ht
    have hzz : coord e (T.symm 0) = z₁ := by
      rw [← hp, coord_param e ⟨hz₁.le, ht⟩]
    refine ((show ContMDiffAt _ _ ∞ (u ∘ param e) ((fun a => coord e (T.symm a)) 0) by
      show ContMDiffAt _ _ ∞ (u ∘ param e) (coord e (T.symm 0))
      rw [hzz]; exact h1).comp 0 hχ.contMDiffAt).congr_of_eventuallyEq (hev u)
  have hG : ContDiffAt ℝ ∞ G 0 :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas hψ hψ0).comp 0 hsm)
  have hGinj : Function.Injective (fderiv ℝ G 0) := by
    have h1 := (contMDiffAt_of_mem_maximalAtlas hψ hψ0).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G 0 =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (u (T.symm 0))).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (u ∘ T.symm) 0) :=
      mfderiv_comp 0 h1 (hsm.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h2
    intro a a' haa
    rw [h2] at haa
    exact himm ((OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
      ⟨(contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)⟩
      hψ0) haa)
  obtain ⟨K, hK0, hK⟩ := (fderiv ℝ G 0 : ℂ →ₗ[ℝ] ℂ).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hGinj)
  have hcont : ContinuousAt (fderiv ℝ G) 0 :=
    (hG.fderiv_right (m := 0) (by simp)).continuousAt
  have hnear : ∀ᶠ φ in 𝓝 (0 : ℂ), ∀ w : ℂ, ‖w‖ ≤ 2 * K * ‖fderiv ℝ G φ w‖ := by
    have h1 := hcont.eventually_mem
      (Metric.ball_mem_nhds _ (show 0 < 1 / (2 * (K : ℝ)) by positivity))
    filter_upwards [h1] with φ hφ w
    rw [mem_ball, dist_eq_norm] at hφ
    have h2 := hK.le_mul_dist w 0
    simp only [dist_zero_right, map_zero, ContinuousLinearMap.coe_coe] at h2
    have h3 : ‖fderiv ℝ G 0 w‖ ≤ ‖fderiv ℝ G φ w‖ + 1 / (2 * K) * ‖w‖ := by
      calc ‖fderiv ℝ G 0 w‖ = ‖fderiv ℝ G φ w - (fderiv ℝ G φ - fderiv ℝ G 0) w‖ := by simp
        _ ≤ ‖fderiv ℝ G φ w‖ + ‖(fderiv ℝ G φ - fderiv ℝ G 0) w‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add le_rfl ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hφ.le (norm_nonneg _)))
    have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 K.coe_nonneg)
    have h5 : (K : ℝ) * (1 / (2 * K) * ‖w‖) = ‖w‖ / 2 := by
      field_simp
    linarith
  have hgood : ∀ᶠ φ in 𝓝[≠] (0 : ℂ), φ ∈ T.target ∧ ‖φ‖ ≤ (D.cut i).rIn ∧
      u (T.symm φ) ∈ ψ.source ∧ DifferentiableAt ℝ G φ := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [T.open_target.mem_nhds h0,
      continuous_norm.continuousAt.eventually (eventually_le_nhds (a := ‖(0 : ℂ)‖)
        (b := (D.cut i).rIn)
        (by simpa using (D.cut i).rIn_pos)),
      hsm.continuousAt.eventually (ψ.open_source.mem_nhds hψ0),
      (hG.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)] with φ a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4.differentiableAt (by simp)⟩
  refine eq_zero_of_norm_sum_pow_le (C := 2 * K * C * D.order i) ?_
  filter_upwards [hvel, hgood, hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with φ ⟨a, haC, ha⟩ ⟨hφT, hφR, hφψ, hGφ⟩ hK' hφ0
  obtain ⟨c, hrc, hc, hcv⟩ := exists_chart_of_ne_centre (ρs := ρs) D (h := h)
    (D.inside i _ ((D.disc i).map_target hφT)) fun j hj hj0 => by
      obtain rfl : i = j := by_contra fun hne =>
        disjoint_left.1 (D.disjoint hne) ((D.disc i).map_target hφT) hj
      exact hφ0 (((D.disc i).right_inv hφT).symm.trans hj0)
  set r := T.symm φ
  have hr : r ∈ T.source := T.map_target hφT
  have hrb : r ∉ (𝓡∂ 2).boundary X := D.inside i r hr
  have hvel := velocity_eq D hJ h hb hb0 hτ0 hmove hc hcv hrc hrb hψ hφψ ha hθ
  have hδ : D.deform q r - v r = ∑ j, q.1 i j * φ ^ (j : ℕ) := by
    rw [D.deform_of_mem q hr, D.eq_pow i r hr,
      show T r = φ from T.right_inv hφT, unfolding_of_le_rIn _ _ hφR]
    ring
  rw [hδ, Complex.ofReal_zero, zero_mul, add_zero] at hvel
  -- the reading in the disc through the chart
  set F : ℂ → ℂ := fun z => ψ (u (c.invFun z))
  set m : ℕ := D.order i
  have hev' : G =ᶠ[𝓝 φ] fun φ' => F (D.value i + φ' ^ m) := by
    filter_upwards [(T.continuousAt_symm hφT).eventually_mem (c.open_source.mem_nhds hrc),
      T.open_target.mem_nhds hφT] with φ' h1 h2
    show ψ (u (T.symm φ')) = ψ (u (c.invFun _))
    have h3 : c.toFun (T.symm φ') = D.value i + φ' ^ m := by
      rw [hcv h1, D.eq_pow i _ (T.map_target h2), show T (T.symm φ') = φ' from T.right_inv h2]
    rw [← h3, c.left_inv' h1]
  have hF := contDiffAt_reading hJ h hc hrc hrb hψ hφψ
  rw [hcv hrc, D.eq_pow i r hr, show T r = φ from T.right_inv hφT] at hF
  have hcomp := ((hF.differentiableAt (by simp)).hasFDerivAt.comp φ
    (((hasDerivAt_pow m φ).const_add (D.value i)).hasFDerivAt.restrictScalars ℝ))
  have hGd := (hcomp.congr_of_eventuallyEq hev').unique hGφ.hasFDerivAt
  rw [D.eq_pow i r hr, show T r = φ from T.right_inv hφT] at hvel
  have hm : 0 < m := D.order_pos i
  set S := ∑ j, q.1 i j * φ ^ (j : ℕ)
  set w : ℂ := S / ((m : ℂ) * φ ^ (m - 1))
  have hden : (m : ℂ) * φ ^ (m - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') (pow_ne_zero _ hφ0)
  have hGw : fderiv ℝ G φ w = a := by
    rw [← hGd, hvel]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, w]
    congr 1
    exact div_mul_cancel₀ S hden
  have h6 := hK' w
  rw [hGw, norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_le_iff₀
    (by positivity)] at h6
  refine h6.trans ?_
  have h7 : 2 * (K : ℝ) * ‖a‖ ≤ 2 * K * C := mul_le_mul_of_nonneg_left haC (by positivity)
  calc 2 * (K : ℝ) * ‖a‖ * ((m : ℝ) * ‖φ‖ ^ (m - 1))
      ≤ 2 * K * C * ((m : ℝ) * ‖φ‖ ^ (m - 1)) := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = 2 * K * C * m * ‖φ‖ ^ (m - 1) := by ring

/-- **The heights follow the translation.**  Velocities near a puncture at east infinity that are
small relative to the distance from the puncture make the height of its level move against the
translation, at the same speed. -/
theorem shift_add_eq_zero {θ : ℝ} (hθ : HasDerivAt τ θ 0) {l : κ} {p : X} (hpE : p ∈ E)
    (hpl : v p = D.centre l) (hsep : ∀ l' ≠ l, (D.bump l').rOut < dist (v p) (D.centre l'))
    {C : ℝ} {N : Set X} (hN : N ∈ 𝓝 p)
    (hvel : ∀ r ∈ N, r ∉ (𝓡∂ 2).boundary X → ∃ a, ‖a‖ ≤ C * ‖H.endChart (u r)‖ ∧
      HasDerivAt (fun s => H.endChart (U s r)) a 0) :
    q.2 l + θ = 0 := by
  by_contra hl
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hba : H.endChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    H.endChart.mem_maximalAtlas_of_contMDiffOn (contMDiffOn_endChart H.1).1
      (contMDiffOn_endChart H.1).2
  have hpb : p ∈ (𝓡∂ 2).boundary X := h.punctures.2.1 (Or.inr hpE)
  have hpP : p ∉ Pm ∪ Pp := fun h' => disjoint_left.1 h.punctures.2.2.2 h' hpE
  obtain ⟨t, lab, -, -, hch⟩ := h.chords
  set t₀ := t (lab ⟨p, hpE⟩).1
  have hvp : v p = 1 + t₀ * Complex.I := (hch ⟨p, hpE⟩).1
  have hup : u p = H.puncture := (h.eq_puncture_iff p).2 hpE
  set S : Set X := N ∩ {r | u r ∈ H.endChart.source} ∩
    ({r | dist (v r) (D.centre l) < (D.bump l).rIn
    ∧ ∀ l' ≠ l, (D.bump l').rOut ≤ dist (v r) (D.centre l')} ∩ (Pm ∪ Pp)ᶜ) ∩ (E \ {p})ᶜ
  have hvc : ContinuousAt v p :=
    h.continuous.2.continuousAt
      ((h.isStripMap.finite.isClosed.isOpen_compl).mem_nhds hpP)
  have hS : S ∈ 𝓝 p := by
    refine inter_mem (inter_mem (inter_mem hN (h.continuous.1.continuousAt.preimage_mem_nhds
      (H.endChart.open_source.mem_nhds (hup ▸ H.endChart_spec.1)))) (inter_mem
      ((hvc.dist continuousAt_const).eventually_lt continuousAt_const
        (by simp [hpl, (D.bump l).rIn_pos]) |>.and (eventually_all.2 fun l' =>
          eventually_imp_distrib_left.2 fun hne =>
            (continuousAt_const.eventually_lt (hvc.dist continuousAt_const) (hsep l' hne)).mono
              fun r hr => hr.le)) (h.isStripMap.finite.isClosed.isOpen_compl.mem_nhds hpP)))
      (((h.punctures.1.subset subset_union_right).subset
        sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun h' => h'.2 rfl)
  obtain ⟨N₀, hN₀, hinj⟩ := h.isStripMap.exists_injOn_nhds_boundary hpb hpP
  obtain ⟨c, hpc, hcS, hc, hcv, -⟩ := h.isStripMap.exists_chart_of_injOn hpP hN₀ hinj hS
  set g : ℂ → ℂ := fun z => H.endChart (u (c.invFun z))
  have hcp : c.toFun p = v p := hcv hpc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (c.open_region.mem_nhds
    ((c.target_eq.subset (c.map_source' hpc)).1))
  rw [hcp, hvp] at hball
  obtain ⟨η, hη, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ η < δ / 2 := ⟨δ / 4, by linarith, by linarith⟩
  have htgt : ∀ σ t' : ℝ, σ ∈ Icc (0 : ℝ) 1 → |σ - 1| < δ / 2 → t' ∈ Icc t₀ (t₀ + η) →
      ((σ : ℂ) + t' * Complex.I) ∈ c.target := fun σ t' hσ hσδ ht' => by
    rw [c.target_eq]
    refine ⟨hball ?_, by simpa [closedStrip] using hσ⟩
    rw [mem_ball, dist_eq_norm, show (σ : ℂ) + t' * Complex.I - (1 + t₀ * Complex.I) =
      ((σ - 1 : ℝ) : ℂ) + ((t' - t₀ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    refine (norm_add_le _ _).trans_lt ?_
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have : |t' - t₀| ≤ η := abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    linarith
  have hgc : ContinuousOn g c.target :=
    H.endChart.continuousOn.comp (h.continuous.1.comp_continuousOn c.continuousOn_invFun)
      fun z hz => (hcS (c.map_target' hz)).1.1.2
  have hσev : ∀ᶠ σ in 𝓝[<] (1 : ℝ), σ ∈ Ioo (0 : ℝ) 1 ∧ |σ - 1| < δ / 2 := by
    filter_upwards [Ioo_mem_nhdsLT (show max 0 (1 - δ / 2) < 1 from max_lt one_pos (by linarith))]
      with σ hσ
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hσ.1
    exact ⟨⟨h1, hσ.2⟩, abs_lt.2 ⟨by linarith, by linarith [hσ.2]⟩⟩
  have hlim : ∀ t' ∈ Icc t₀ (t₀ + η), Tendsto (fun σ : ℝ => g (σ + t' * Complex.I)) (𝓝[<] 1)
      (𝓝 (g (1 + t' * Complex.I))) := fun t' ht' => by
    refine (hgc _ (by simpa using htgt 1 t' ⟨zero_le_one, le_rfl⟩ (by simpa using half_pos hδ) ht')
      ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, hσev.mono fun σ hσ =>
        htgt σ t' (Ioo_subset_Icc_self hσ.1) hσ.2 ht'⟩)
    have hcc : Continuous fun σ : ℝ => (σ : ℂ) + t' * Complex.I := by fun_prop
    simpa using (hcc.tendsto 1).mono_left nhdsWithin_le_nhds
  have h1 := eq_zero_of_norm_deriv_le (g := g) (t₀ := t₀) (η := η)
    (C := C / |q.2 l + θ|) hη.le ?_ ?_
    (hlim _ ⟨by linarith, le_rfl⟩)
  · -- the end of the segment is off the punctures
    have hzt := htgt 1 (t₀ + η) ⟨zero_le_one, le_rfl⟩ (by simpa using half_pos hδ)
      ⟨by linarith, le_rfl⟩
    rw [Complex.ofReal_one] at hzt
    set r := c.invFun (1 + (t₀ + η : ℝ) * Complex.I)
    have hr : r ∈ c.source := c.map_target' hzt
    obtain ⟨⟨⟨-, hrsrc⟩, -⟩, hrE⟩ := hcS hr
    have hvr : v r = 1 + (t₀ + η : ℝ) * Complex.I := by rw [← hcv hr]; exact c.right_inv' hzt
    have hrnE : r ∉ E := fun hE' => hrE ⟨hE', fun hrp => by
      rw [show r = p from hrp, hvp] at hvr
      have := congrArg Complex.im hvr
      simp at this
      linarith⟩
    exact FlatSystem.endChart_ne_zero hrsrc (fun hu => hrnE ((h.eq_puncture_iff r).1 hu)) h1
  · filter_upwards [hσev] with σ hσ t' ht'
    have hzt := htgt σ t' (Ioo_subset_Icc_self hσ.1) hσ.2 ht'
    set z : ℂ := (σ : ℂ) + t' * Complex.I
    set r := c.invFun z
    have hr : r ∈ c.source := c.map_target' hzt
    have hrz : c.toFun r = z := c.right_inv' hzt
    obtain ⟨⟨⟨hrN, hrsrc⟩, ⟨hd1, hd2⟩, -⟩, -⟩ := hcS hr
    have hrb : r ∉ (𝓡∂ 2).boundary X := fun hb' =>
      (c.mem_boundary_iff r hr).1 hb' (by simpa [hrz, z] using hσ.1)
    obtain ⟨a, ha, hda⟩ := hvel r hrN hrb
    have hvel' := velocity_eq D hJ h hb hb0 hτ0 hmove hc hcv hr hrb hba hrsrc
      hda hθ
    have hvr : v r = z := by rw [← hcv hr, hrz]
    have hδr : D.deform q r - v r = q.2 l • Complex.I := by
      have hcore : ∀ i, r ∉ D.core i := fun i hi => by
        have := D.separated i r (D.core_subset i hi) l
        have := (D.bump l).rIn_lt_rOut
        linarith [show dist (v r) (D.centre l) < (D.bump l).rIn from hd1]
      rw [D.deform_of_notMem_core q hcore, heightShift_of_dist_le _ _ hd1.le hd2,
        add_sub_cancel_left, Complex.real_smul, mul_comm]
    rw [hδr, ← Complex.real_smul (x := θ), ← add_smul, map_smul, hvr] at hvel'
    have hgd : HasDerivAt (fun t : ℝ => g ((σ : ℂ) + t * Complex.I))
        (fderiv ℝ g z Complex.I) t' := by
      have hF := contDiffAt_reading hJ h hc hr hrb hba hrsrc
      rw [hrz] at hF
      have hline : HasDerivAt (fun t : ℝ => (σ : ℂ) + t * Complex.I) Complex.I t' := by
        simpa using ((hasDerivAt_id t').ofReal_comp.mul_const Complex.I).const_add (σ : ℂ)
      exact (hF.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t' hline
    refine ⟨_, hgd, ?_⟩
    rw [hvel', norm_smul, Real.norm_eq_abs] at ha
    rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.2 hl), mul_comm]
    exact ha
  · have := hlim t₀ ⟨le_rfl, by linarith⟩
    rwa [show g (1 + t₀ * Complex.I) = 0 by
      simp only [g]
      rw [← hvp, ← hcp, c.left_inv' hpc, hup, H.endChart_spec.2.1]] at this

end Still

end BorderedFloer.Isotopy
