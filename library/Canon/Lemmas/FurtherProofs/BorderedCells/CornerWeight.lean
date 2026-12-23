/-
The weight of the disc of a cell at one corner.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.DiscStructure
import Canon.Lemmas.FurtherProofs.BorderedCells.FlatQuarter
import Canon.Lemmas.FurtherProofs.BorderedCells.WeightProduct
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# The weight at a corner

At a corner the closed disc of a cell lies in one quarter of a flat chart.  There a linear function
of the chart, positive on the quarter, divided by a small number and bent is superharmonic for all
the structures.  Its root, continued by one, is a weight that tends to zero at the corner alone.

## Main results

* `FurtherProofs.BorderedCells.exists_isWeight_corner`: the weight.
-/

open Set Filter Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients BorderedFloer
  BorderedFloer.Strips FloerTheory.BorderedNice
open BorderedFloer.CurveBootstrap (area)
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherProofs.BorderedCells

/-- The power `- 3 / 2` of the distance to a point is integrable near the point. -/
theorem integrableOn_norm_sub_rpow (c : ℂ) (r : ℝ) :
    IntegrableOn (fun z : ℂ => ‖z - c‖ ^ (-(3 / 2) : ℝ)) (ball c r) := by
  have h0 : IntegrableOn (fun z : ℂ => ‖z‖ ^ (-(3 / 2) : ℝ)) (ball 0 r) := by
    rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure ℂ))
      (f := fun t : ℝ => t ^ (-(3 / 2) : ℝ)), Complex.finrank_real_complex]
    rcases le_or_gt r 0 with hr | hr
    · simp [Ioo_eq_empty_of_le hr]
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(1 / 2)) hr).2
      (by norm_num)).congr_fun (fun t ht => ?_) measurableSet_Ioo
    simp only [Nat.add_one_sub_one, pow_one, smul_eq_mul]
    rw [← Real.rpow_one_add' ht.1.le (by norm_num)]
    norm_num
  rw [← (measurePreserving_sub_right volume c).integrableOn_comp_preimage
    (MeasurableEquiv.subRight c).measurableEmbedding] at h0
  have he : (fun z : ℂ => z - c) ⁻¹' ball 0 r = ball c r := by
    ext z
    simp [mem_ball, dist_eq_norm]
  rwa [he] at h0

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} {C : Cell H x y ρs n}
  {Φ : ℂ → H.Surface} {J : H.StructureFamily} {V : Set H.Surface}

/-- In a holomorphic chart the structures are complex structures that keep the orientation. -/
theorem coefficients_sq_area
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (x₀ : H.Surface)
    {ζ : ℂ} (hζ : ζ ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).target) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (v : ℂ) :
    coefficients J x₀ (r, ζ) (coefficients J x₀ (r, ζ) v) = -v ∧
      0 ≤ area v (coefficients J x₀ (r, ζ) v) := by
  set e := extChartAt 𝓘(ℝ, ℂ) x₀
  obtain ⟨c, hc, -, hJc⟩ := exists_apply_eq_coefficients x₀ (e.map_target hζ)
  rw [e.right_inv hζ] at hJc
  set K : ℂ →L[ℝ] ℂ := J r (e.symm ζ)
  have hK : ∀ w, coefficients J x₀ (r, ζ) w = c * K (c⁻¹ * w) := fun w => by
    have h : K (c⁻¹ * w) = c⁻¹ * coefficients J x₀ (r, ζ) (c * (c⁻¹ * w)) := hJc J r _
    rw [h, mul_inv_cancel_left₀ hc, mul_inv_cancel_left₀ hc]
  have hsq : ∀ w, K (K w) = -w := hJ.1.1 r hr _
  refine ⟨by rw [hK, hK, inv_mul_cancel_left₀ hc, hsq, mul_neg, mul_inv_cancel_left₀ hc], ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp [area]
  have hpos : 0 < ((starRingEnd ℂ) (c⁻¹ * v) * K (c⁻¹ * v)).im :=
    (hJ.2 r hr).1 _ (c⁻¹ * v) (mul_ne_zero (inv_ne_zero hc) hv)
  have h1 : area v (c * K (c⁻¹ * v)) = ((starRingEnd ℂ) v * (c * K (c⁻¹ * v))).im := by
    simp only [area, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h2 : (starRingEnd ℂ) v * (c * K (c⁻¹ * v)) =
      (Complex.normSq c : ℝ) * ((starRingEnd ℂ) (c⁻¹ * v) * K (c⁻¹ * v)) := by
    have hc' : (starRingEnd ℂ) c ≠ 0 := by simpa using hc
    rw [(starRingEnd ℂ).map_mul, map_inv₀ (starRingEnd ℂ), Complex.normSq_eq_conj_mul_self]
    generalize K (c⁻¹ * v) = u
    field_simp
  rw [hK, h1, h2, Complex.im_ofReal_mul]
  exact mul_nonneg (Complex.normSq_nonneg _) hpos.le

variable (C) in
/-- **The function at a corner.**  Near a corner a smooth function of the holomorphic chart without
critical point is comparable on the closed disc of the cell to the distance from the corner, and
bent it is superharmonic for the structures. -/
theorem exists_corner_function (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {a : H.Surface}
    (ha : a ∈ x.1 \ y.1 ∪ y.1 \ x.1) {W : Set H.Surface} (hW : W ∈ 𝓝 a) :
    ∃ (b : OpenPartialHomeomorph H.Surface ℂ) (L : ℂ → ℝ) (ℓ M : ℝ), 0 < ℓ ∧ 0 < M ∧
      IsFlatChart H b ∧ a ∈ b.source ∧ b.source ⊆ W ∩ (extChartAt 𝓘(ℝ, ℂ) a).source ∧
      closedBall 0 ℓ ⊆ b.target ∧ ∀ p ∈ b.source, let ζ := extChartAt 𝓘(ℝ, ℂ) a p
        ContDiffAt ℝ 2 L ζ ∧ ‖fderiv ℝ L ζ‖ ≤ M ∧
        dist ζ (extChartAt 𝓘(ℝ, ℂ) a a) ≤ M * ‖b p‖ ∧ L ζ ≤ 2 * ‖b p‖ ∧
        (p ∈ C.param '' closedBall 0 1 → ‖b p‖ ≤ L ζ) ∧
        ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ L ζ →
          0 ≤ curl (fun ζ => (fderiv ℝ (fun ζ => bend (L ζ / ℓ)) ζ).comp
            (coefficients J a (r, ζ))) ζ := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  set e := extChartAt 𝓘(ℝ, ℂ) a
  have hab := mem_curves_of_mem_corners ha
  have hpun : a ≠ H.puncture := fun h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hab.2
    exact disjoint_left.1 (H.circle_spec.1 l).2 (h ▸ hl) H.endChart_spec.1
  obtain ⟨b₀, hab₀, hb₀W, hb₀⟩ := exists_isFlatChart hpun
    (isOpen_interior.inter (isOpen_extChartAt_source (I := 𝓘(ℝ, ℂ)) a))
    ⟨mem_interior_iff_mem_nhds.2 hW, mem_extChartAt_source a⟩
  obtain ⟨hb0, -, -⟩ := flatChart_apply_eq_zero hab hb₀ hab₀
  obtain ⟨σ, τ, hσ, hτ, hq⟩ := exists_flat_quarter C hn ha hb₀ hab₀
  set L : ℂ → ℝ := fun ζ => σ * (b₀ (e.symm ζ)).re + τ * (b₀ (e.symm ζ)).im
  set U := e.target ∩ e.symm ⁻¹' b₀.source
  have hU : IsOpen U := (continuousOn_extChartAt_symm a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) b₀.open_source
  have hea : e a ∈ U := ⟨mem_extChartAt_target a, by
    rw [mem_preimage, e.left_inv (mem_extChartAt_source a)]; exact hab₀⟩
  have hβ : ContDiffOn ℝ ∞ (fun ζ => b₀ (e.symm ζ)) U :=
    contMDiffOn_iff_contDiffOn.1 (hb₀.smooth.comp ((contMDiffOn_extChartAt_symm a).mono
      inter_subset_left) fun ζ hζ => hζ.2)
  have hL : ContDiffOn ℝ 2 L U := by
    have h := hβ.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from
      WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))
    exact (contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn h)).add
      (contDiffOn_const.mul (Complex.imCLM.contDiff.comp_contDiffOn h))
  have hLe : ∀ p ∈ b₀.source, L (e p) = σ * (b₀ p).re + τ * (b₀ p).im := fun p hp => by
    simp only [L, e.left_inv (hb₀W hp).2]
  have h0t : (0 : ℂ) ∈ b₀.target := hb0 ▸ b₀.map_source hab₀
  have hs0 : b₀.symm 0 = a := by rw [← hb0, b₀.left_inv hab₀]
  -- the inverse coordinates are differentiable
  set γ : ℂ → ℂ := fun w => e (b₀.symm w)
  have hγ : DifferentiableAt ℝ γ 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e (b₀.symm 0) :=
      contMDiffAt_extChartAt' (by rw [hs0]; exact mem_chart_source ℂ a)
    exact (contMDiffAt_iff_contDiffAt.1 (h1.comp 0 (hb₀.smooth_symm.contMDiffAt
      (b₀.open_target.mem_nhds h0t)))).differentiableAt (by simp)
  have hγ0 : γ 0 = e a := by simp only [γ, hs0]
  have hLc : fderiv ℝ L (e a) ≠ 0 := fun h0 => by
    have hd : HasFDerivAt L (fderiv ℝ L (γ 0)) (γ 0) := by
      rw [hγ0]
      exact ((hL.contDiffAt (hU.mem_nhds hea)).differentiableAt (by simp)).hasFDerivAt
    have h1 := hd.comp (0 : ℂ) hγ.hasFDerivAt
    rw [hγ0, h0, ContinuousLinearMap.zero_comp] at h1
    have h2 : HasFDerivAt (L ∘ γ) (σ • Complex.reCLM + τ • Complex.imCLM) 0 := by
      refine ((σ • Complex.reCLM + τ • Complex.imCLM).hasFDerivAt (x := 0)).congr_of_eventuallyEq ?_
      filter_upwards [b₀.open_target.mem_nhds h0t] with w hw
      simp [γ, hLe _ (b₀.map_target hw), b₀.right_inv hw]
    have h3 := DFunLike.congr_fun (h1.unique h2) (1 : ℂ)
    simp only [zero_apply, add_apply, smul_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.one_re, Complex.one_im, smul_eq_mul, mul_one, mul_zero,
      add_zero] at h3
    rcases hσ with h | h <;> rw [h] at h3 <;> norm_num at h3
  obtain ⟨ρ, hρ, hρU, ℓ₀, hℓ₀, hcurl⟩ := exists_curl_bend_nonneg hU hea
    (((contDiffOn_coefficients hJ.1.2 a).mono (prod_mono_right inter_subset_left)).of_le
      (by exact_mod_cast le_top)) (fun r hr ζ hζ v => coefficients_sq_area hJ a hζ.1 hr v) hL hLc
  obtain ⟨M₁, hM₁⟩ := hγ.isBigO_sub.bound
  rw [hγ0] at hM₁
  have hec : Tendsto e (𝓝 a) (𝓝 (e a)) := continuousAt_extChartAt a
  have hbc : Tendsto b₀ (𝓝 a) (𝓝 0) := hb0 ▸ b₀.continuousAt hab₀
  have hev : ∀ᶠ p in 𝓝 a, p ∈ b₀.source ∧ e p ∈ ball (e a) ρ ∧
      ‖fderiv ℝ L (e p)‖ < ‖fderiv ℝ L (e a)‖ + 1 ∧ ‖γ (b₀ p) - e a‖ ≤ M₁ * ‖b₀ p - 0‖ ∧
      (p ∈ C.param '' closedBall 0 1 → 0 ≤ σ * (b₀ p).re ∧ 0 ≤ τ * (b₀ p).im) :=
    (b₀.open_source.eventually_mem hab₀).and <|
      (hec.eventually (eventually_mem_set.2 (ball_mem_nhds _ hρ))).and <|
      (hec.eventually (((hL.continuousOn_fderiv_of_isOpen hU (by norm_num)).continuousAt
        (hU.mem_nhds hea)).norm.eventually (gt_mem_nhds (lt_add_one _)))).and <|
      (hbc.eventually hM₁).and hq
  obtain ⟨N, hN, hNo, haN⟩ := eventually_nhds_iff.1 hev
  set b := b₀.restrOpen N hNo
  have hbs : ∀ p ∈ b.source, p ∈ b₀.source ∧ p ∈ N := fun p hp => hp
  obtain ⟨ℓ₁, hℓ₁, hℓ₁b⟩ := Metric.isOpen_iff.1 b.open_target 0
    (hb0 ▸ b.map_source (x := a) ⟨hab₀, haN⟩)
  set M := max (max (‖fderiv ℝ L (e a)‖ + 1) M₁) 1
  refine ⟨b, L, min ℓ₀ (ℓ₁ / 2), M, lt_min hℓ₀ (half_pos hℓ₁), lt_max_of_lt_right one_pos,
    hb₀.restrOpen hNo, ⟨hab₀, haN⟩, fun p hp => ⟨interior_subset (hb₀W hp.1).1, (hb₀W hp.1).2⟩,
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hℓ₁))).trans hℓ₁b,
    fun p hp => ?_⟩
  obtain ⟨hp0, hpN⟩ := hbs p hp
  obtain ⟨-, hpρ, hpd, hpγ, hpq⟩ := hN p hpN
  have hbp : b p = b₀ p := rfl
  have habs : ∀ {s : ℝ}, s = 1 ∨ s = -1 → |s| = 1 := by rintro s (rfl | rfl) <;> simp
  refine ⟨hL.contDiffAt (hU.mem_nhds (hρU hpρ)), hpd.le.trans ((le_max_left _ _).trans
    (le_max_left _ _)), ?_, ?_, fun hpC => ?_, fun r hr hp0' =>
      hcurl _ ⟨lt_min hℓ₀ (half_pos hℓ₁), min_le_left _ _⟩ r hr _ hpρ hp0'⟩
  · rw [dist_eq_norm, hbp]
    simp only [γ, b₀.left_inv hp0, sub_zero] at hpγ
    exact hpγ.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
      (norm_nonneg _))
  · rw [hLe p hp0, hbp]
    have h1 := (le_abs_self (σ * (b₀ p).re)).trans_eq (by rw [abs_mul, habs hσ, one_mul])
    have h2 := (le_abs_self (τ * (b₀ p).im)).trans_eq (by rw [abs_mul, habs hτ, one_mul])
    linarith [Complex.abs_re_le_norm (b₀ p), Complex.abs_im_le_norm (b₀ p)]
  · obtain ⟨h1, h2⟩ := hpq hpC
    rw [hLe p hp0, hbp]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    rw [← abs_of_nonneg h1, ← abs_of_nonneg h2, abs_mul, abs_mul, habs hσ, habs hτ, one_mul,
      one_mul]

/-- The inverse of a power of the distance from a value of an injective holomorphic function is
integrable against the square of the derivative. -/
theorem integrableOn_deriv_mul_rpow {h : ℂ → ℂ} {A : Set ℂ} {c : ℂ} {r : ℝ} (hA : IsOpen A)
    (hh : DifferentiableOn ℂ h A) (hi : InjOn h A) (hm : MapsTo h A (ball c r)) :
    IntegrableOn (fun z => ‖deriv h z‖ ^ 2 * ‖h z - c‖ ^ (-(3 / 2) : ℝ)) A := by
  have hd : ∀ z ∈ A, HasFDerivWithinAt h (ContinuousLinearMap.mul ℝ ℂ (deriv h z)) A z :=
    fun z hz => by
      refine (((hh.differentiableAt (hA.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars
        ℝ).congr_fderiv ?_).hasFDerivWithinAt
      ext v
      simp [mul_comm]
  refine ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hA.measurableSet hd hi
    fun ζ => ‖ζ - c‖ ^ (-(3 / 2) : ℝ)).1
      ((integrableOn_norm_sub_rpow c r).mono_set hm.image_subset)).congr_fun (fun z _ => ?_)
        hA.measurableSet
  have hdet : (ContinuousLinearMap.mul ℝ ℂ (deriv h z)).det = ‖deriv h z‖ ^ 2 := by
    rw [FloerAnalysis.det_eq_im_conj_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
  simp only [hdet, smul_eq_mul, abs_of_nonneg (sq_nonneg ‖deriv h z‖)]

/-- **The weight at a corner.**  For the structures on the disc of a cell there is a weight that
tends to zero at one given corner alone and is one outside a given neighbourhood of it.  Its square
is at most a multiple of the distance from the corner in a flat chart. -/
theorem exists_isWeight_corner (hΦ : C.IsDiscParam Φ) (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {c : ℂ}
    (hc : c ∈ C.cornerSet Φ) {O : Set ℂ} (hO : O ∈ 𝓝 c) :
    ∃ w, IsWeight (discStructure Φ J) {c} w ∧ (∀ z ∈ ball (0 : ℂ) 1, z ∉ O → w z = 1) ∧
      ∃ (b : OpenPartialHomeomorph H.Surface ℂ) (A : ℝ), IsFlatChart H b ∧ Φ c ∈ b.source ∧
        ∀ z ∈ ball (0 : ℂ) 1, Φ z ∈ b.source → w z ^ 2 ≤ A * ‖b (Φ z)‖ := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hcb : c ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hc.1
  set e := extChartAt 𝓘(ℝ, ℂ) (Φ c)
  obtain ⟨b, L, ℓ, M, hℓ, hM, hb, hab, hbW, hbℓ, hL⟩ := exists_corner_function C hn hJ hc.2
    (hΦ.eventually_mem hcb hO)
  obtain ⟨hb0, -, -⟩ := flatChart_apply_eq_zero (mem_curves_of_mem_corners hc.2) hb hab
  have hB := isOpen_ball (x := (0 : ℂ)) (ε := 1)
  set h : ℂ → ℂ := fun z => e (Φ z)
  set G : ℂ → ℝ := fun z => if Φ z ∈ b.source then bend (L (h z) / ℓ) else 1
  set w : ℂ → ℝ := fun z => √(G z)
  have hD : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∈ C.param '' closedBall 0 1 := fun z hz =>
    hΦ.bijOn.mapsTo hz
  have hle : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∈ b.source → ‖b (Φ z)‖ ≤ L (h z) := fun z hz hzb =>
    (hL _ hzb).2.2.2.2.1 (hD z hz)
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ c → Φ z ∈ b.source → 0 < ‖b (Φ z)‖ :=
    fun z hz hzc hzb => norm_pos_iff.2 fun h0 => hzc (hΦ.bijOn.injOn hz hcb
      (b.injOn hzb hab (h0.trans hb0.symm)))
  -- near a point over the chart the function is the bent one, near another point it is one
  have hnear : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∈ b.source →
      ∀ᶠ y in 𝓝[closedBall 0 1] z, Φ y ∈ b.source := fun z hz hzb =>
    (hΦ.continuousOn z hz).eventually (b.open_source.mem_nhds hzb)
  have hfar : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∉ b.source →
      ∀ᶠ y in 𝓝[closedBall 0 1] z, G y = 1 := fun z hz hzb => by
    have hK : IsClosed (b.symm '' closedBall 0 ℓ) :=
      ((isCompact_closedBall 0 ℓ).image_of_continuousOn (b.continuousOn_symm.mono hbℓ)).isClosed
    have hzK : Φ z ∉ b.symm '' closedBall 0 ℓ := by
      rintro ⟨v, hv, e⟩
      exact hzb (e ▸ b.map_target (hbℓ hv))
    filter_upwards [(hΦ.continuousOn z hz).eventually (hK.isOpen_compl.mem_nhds hzK),
      self_mem_nhdsWithin] with y hy hyb
    simp only [G]
    split_ifs with hys
    · refine bend_eq_one ((one_le_div hℓ).2 (le_trans (le_of_lt ?_) (hle y hyb hys)))
      by_contra hcon
      exact hy ⟨b (Φ y), by simpa using not_lt.1 hcon, b.left_inv hys⟩
    · rfl
  have hopen : ∀ {z : ℂ} {p : ℂ → Prop}, z ∈ ball (0 : ℂ) 1 →
      (∀ᶠ y in 𝓝[closedBall 0 1] z, p y) → ∀ᶠ y in 𝓝 z, p y := fun hz h => by
    rwa [nhdsWithin_eq_nhds.2 (mem_of_superset (hB.mem_nhds hz) ball_subset_closedBall)] at h
  set A₀ := ball (0 : ℂ) 1 ∩ Φ ⁻¹' b.source
  have hA₀ : IsOpen A₀ := isOpen_disc_inter_preimage hΦ b.open_source
  have hh : DifferentiableOn ℂ h A₀ :=
    (differentiableOn_chart_comp hΦ _).mono fun z hz => ⟨hz.1, (hbW hz.2).2⟩
  have hGb : ∀ z ∈ A₀, G =ᶠ[𝓝 z] fun y => bend (L (h y) / ℓ) := fun z hz => by
    filter_upwards [hA₀.mem_nhds hz] with y hy using if_pos hy.2
  have hG1 : ∀ z ∈ ball (0 : ℂ) 1, Φ z ∉ b.source → G =ᶠ[𝓝 z] fun _ => 1 := fun z hz hzb =>
    hopen hz (hfar z (ball_subset_closedBall hz) hzb)
  have hbend : ∀ z ∈ A₀, ContDiffAt ℝ 2 (fun ζ => bend (L ζ / ℓ)) (h z) := fun z hz =>
    contDiff_bend.contDiffAt.comp _ ((hL _ hz.2).1.div_const ℓ)
  have hGs : ContDiffOn ℝ 2 G (ball 0 1) := fun z hz => by
    by_cases hzb : Φ z ∈ b.source
    · exact (((hbend z ⟨hz, hzb⟩).comp z (((hh.contDiffOn hA₀).contDiffAt
        (hA₀.mem_nhds ⟨hz, hzb⟩)).restrict_scalars ℝ)).congr_of_eventuallyEq
          (hGb z ⟨hz, hzb⟩)).contDiffWithinAt
    · exact (contDiffAt_const.congr_of_eventuallyEq (hG1 z hz hzb)).contDiffWithinAt
  have hGle : ∀ z, G z ≤ 1 := fun z => by
    simp only [G]
    split_ifs
    exacts [bend_le_one _, le_rfl]
  have hGmin : ∀ z ∈ closedBall (0 : ℂ) 1, Φ z ∈ b.source → min (‖b (Φ z)‖ / ℓ) 1 ≤ G z :=
    fun z hz hzb => by
      have h1 := hle z hz hzb
      simp only [G, if_pos hzb]
      exact (min_le_min_right 1 (div_le_div_of_nonneg_right h1 hℓ.le)).trans
        (min_le_bend (div_nonneg ((norm_nonneg _).trans h1) hℓ.le))
  have hne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ c := fun z hz h => by
    rw [h, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hc.1] at hz
    exact lt_irrefl _ hz
  have hG0 : ∀ z ∈ ball (0 : ℂ) 1, 0 < G z := fun z hz => by
    by_cases hzb : Φ z ∈ b.source
    · have hz' := ball_subset_closedBall hz
      exact (lt_min (div_pos (hpos z hz' (hne z hz) hzb) hℓ) one_pos).trans_le (hGmin z hz' hzb)
    · rw [show G z = 1 from if_neg hzb]
      exact one_pos
  have hwG : ∀ z ∈ ball (0 : ℂ) 1, w z ^ 2 = G z := fun z hz => Real.sq_sqrt (hG0 z hz).le
  have hwle : ∀ z, w z ≤ 1 := fun z => Real.sqrt_le_one.2 (hGle z)
  have hGw : ∀ z ∈ ball (0 : ℂ) 1, G z ≤ w z := fun z hz => by
    rw [← hwG z hz]
    exact pow_le_of_le_one (Real.sqrt_nonneg _) (hwle z) two_ne_zero
  have hws : ContDiffOn ℝ 2 w (ball 0 1) := hGs.sqrt fun z hz => (hG0 z hz).ne'
  have hwev : ∀ z ∈ ball (0 : ℂ) 1, (fun y => w y ^ 2) =ᶠ[𝓝 z] G := fun z hz => by
    filter_upwards [hB.mem_nhds hz] with y hy using hwG y hy
  have hA : ∀ z ∈ ball (0 : ℂ) 1, Φ z ∈ b.source → w z ^ 2 ≤ 6 / ℓ * ‖b (Φ z)‖ := fun z hz hzb => by
    have h1 := hle z (ball_subset_closedBall hz) hzb
    rw [hwG z hz]
    simp only [G, if_pos hzb]
    calc bend (L (h z) / ℓ) ≤ 3 * (L (h z) / ℓ) :=
          bend_le_mul (div_nonneg ((norm_nonneg _).trans h1) hℓ.le)
      _ ≤ 3 * (2 * ‖b (Φ z)‖ / ℓ) := by
          have h2 : L (h z) ≤ 2 * ‖b (Φ z)‖ := (hL _ hzb).2.2.2.1
          gcongr
      _ = 6 / ℓ * ‖b (Φ z)‖ := by ring
  refine ⟨w, ⟨hws, fun z hz => ⟨Real.sqrt_pos.2 (hG0 z hz), hwle z⟩, ?_, fun r hr z hz => ?_, ?_,
    fun c' hc' hcS => ?_, ?_⟩, fun z hz hzO => ?_, b, 6 / ℓ, hb, hab, hA⟩
  · exact (((hws.pow 2).fderiv_of_isOpen hB (m := 1) (by norm_num)).comp contDiffOn_snd
      fun q hq => hq.2).clm_comp (((contDiffOn_discStructure hΦ hJ).mono
        (prod_mono_left Ioo_subset_Icc_self)).of_le (by exact_mod_cast le_top))
  · have key : ∀ {g : ℂ → ℝ}, G =ᶠ[𝓝 z] g →
        fderiv ℝ (fun y => (fderiv ℝ (fun y => w y ^ 2) y).comp (discStructure Φ J r y)) z =
          fderiv ℝ (fun y => (fderiv ℝ g y).comp (discStructure Φ J r y)) z := fun hg =>
      Filter.EventuallyEq.fderiv_eq (((hwev z hz).trans hg).fderiv.mono fun y hy =>
        congrArg (fun T : ℂ →L[ℝ] ℝ => T.comp (discStructure Φ J r y)) hy)
    by_cases hzb : Φ z ∈ b.source
    · rw [key (hGb z ⟨hz, hzb⟩)]
      have hr' := Ioo_subset_Icc_self hr
      exact (mul_nonneg (sq_nonneg _) ((hL _ hzb).2.2.2.2.2 r hr' ((norm_nonneg _).trans
        (hle z (ball_subset_closedBall hz) hzb)))).trans_eq
          (curl_discStructure hΦ hJ (Φ c) hz (hbW hzb).2 hr' (hbend z ⟨hz, hzb⟩)).symm
    · rw [key (hG1 z hz hzb)]
      simp
  · intro c' hc'
    rw [mem_singleton_iff.1 hc']
    have hΦc : Tendsto Φ (𝓝[ball 0 1] c) (𝓝 (Φ c)) :=
      (hΦ.continuousOn c hcb).mono ball_subset_closedBall
    have h1 : Tendsto (fun z => √(6 / ℓ * ‖b (Φ z)‖)) (𝓝[ball 0 1] c) (𝓝 0) := by
      have h2 := ((((b.continuousAt hab).tendsto.comp hΦc).norm).const_mul (6 / ℓ)).sqrt
      rw [hb0, norm_zero, mul_zero, Real.sqrt_zero] at h2
      exact h2
    refine squeeze_zero' (Eventually.of_forall fun z => Real.sqrt_nonneg _) ?_ h1
    filter_upwards [self_mem_nhdsWithin, hΦc.eventually (b.open_source.mem_nhds hab)] with z hz hzb
    exact Real.le_sqrt_of_sq_le (hA z hz hzb)
  · have hcb' : c' ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hc'.le
    have hball : 𝓝[ball 0 1] c' ≤ 𝓝[closedBall 0 1] c' := nhdsWithin_mono _ ball_subset_closedBall
    by_cases hzb : Φ c' ∈ b.source
    · have h0 := hpos c' hcb' hcS hzb
      refine ⟨min (‖b (Φ c')‖ / 2 / ℓ) 1, lt_min (by positivity) one_pos, ?_⟩
      have h1 : ∀ᶠ z in 𝓝[closedBall 0 1] c', ‖b (Φ c')‖ / 2 < ‖b (Φ z)‖ :=
        (((b.continuousAt hzb).tendsto.comp (hΦ.continuousOn c' hcb')).norm).eventually
          (lt_mem_nhds (half_lt_self h0))
      filter_upwards [self_mem_nhdsWithin, hball (hnear c' hcb' hzb), hball h1] with z hz hz1 hz2
      refine le_trans ?_ ((hGmin z (ball_subset_closedBall hz) hz1).trans (hGw z hz))
      gcongr
    · refine ⟨1, one_pos, ?_⟩
      filter_upwards [hball (hfar c' hcb' hzb)] with z hz
      simp only [w, hz, Real.sqrt_one, le_refl]
  · set A' := ball (0 : ℂ) 1 ∩ Φ ⁻¹' (b.source ∩ b ⁻¹' ball 0 ℓ)
    have hA'o : IsOpen A' :=
      isOpen_disc_inter_preimage hΦ (b.isOpen_inter_preimage isOpen_ball)
    have hi : InjOn h A' := fun z hz z' hz' he =>
      hΦ.bijOn.injOn (ball_subset_closedBall hz.1) (ball_subset_closedBall hz'.1)
        (e.injOn (hbW hz.2.1).2 (hbW hz'.2.1).2 he)
    have hm : MapsTo h A' (ball (e (Φ c)) (M * ℓ)) := fun z hz =>
      ((hL _ hz.2.1).2.2.1).trans_lt (mul_lt_mul_of_pos_left (by simpa using hz.2.2) hM)
    have hF := integrableOn_deriv_mul_rpow hA'o (hh.mono fun z hz => ⟨hz.1, hz.2.1⟩) hi hm
    set F : ℂ → ℝ := fun z => ‖deriv h z‖ ^ 2 * ‖h z - e (Φ c)‖ ^ (-(3 / 2) : ℝ)
    set B := (3 * M / ℓ) ^ 2 / 4 / (M * ℓ) ^ (-(3 / 2) : ℝ)
    have hB0 : 0 ≤ B := by positivity
    have hF0 : ∀ z, 0 ≤ A'.indicator F z := fun z =>
      indicator_nonneg (fun z _ => by positivity) z
    refine (((integrable_indicator_iff hA'o.measurableSet).2 hF).integrableOn.const_mul B).mono'
      (ContinuousOn.aestronglyMeasurable (((hws.continuousOn_fderiv_of_isOpen hB
        (by norm_num)).norm.pow 2).div hws.continuousOn fun z hz =>
          (Real.sqrt_pos.2 (hG0 z hz)).ne') measurableSet_ball)
      ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
    have hw0 : 0 < w z := Real.sqrt_pos.2 (hG0 z hz)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hzero : fderiv ℝ G z = 0 → ‖fderiv ℝ w z‖ ^ 2 / w z ≤ B * A'.indicator F z := fun h0 => by
      have h1 := (((hGs.contDiffAt (hB.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.sqrt
        (hG0 z hz).ne').fderiv
      rw [h0, smul_zero] at h1
      rw [show fderiv ℝ w z = 0 from h1, norm_zero, zero_pow two_ne_zero, zero_div]
      exact mul_nonneg hB0 (hF0 z)
    by_cases hzb : Φ z ∈ b.source
    swap
    · exact hzero (by rw [(hG1 z hz hzb).fderiv_eq, fderiv_fun_const, Pi.zero_apply])
    obtain ⟨hLs, hLM, hdist, -, -, -⟩ := hL _ hzb
    have hLz := hle z (ball_subset_closedBall hz) hzb
    set t := L (h z) / ℓ
    set D := fderiv ℝ L (h z)
    set m := ContinuousLinearMap.mul ℝ ℂ (deriv h z)
    have hh1 : HasFDerivAt h m z := by
      refine ((hh.differentiableAt (hA₀.mem_nhds ⟨hz, hzb⟩)).hasDerivAt.hasFDerivAt.restrictScalars
        ℝ).congr_fderiv ?_
      ext v
      simp [m, mul_comm]
    have hG' : HasFDerivAt G (bendDeriv t • ℓ⁻¹ • D.comp m) z := by
      have h1 : HasFDerivAt (fun y => L (h y) / ℓ) (ℓ⁻¹ • D.comp m) z := by
        simp only [div_eq_inv_mul]
        exact ((hLs.differentiableAt (by simp)).hasFDerivAt.comp z hh1).const_mul ℓ⁻¹
      have h2 : HasFDerivAt (bend ∘ fun y => L (h y) / ℓ) (bendDeriv t • ℓ⁻¹ • D.comp m) z :=
        (hasDerivAt_bend t).comp_hasFDerivAt z h1
      exact h2.congr_of_eventuallyEq (hGb z ⟨hz, hzb⟩)
    rcases le_or_gt 1 t with ht1 | ht1
    · exact hzero (by rw [hG'.fderiv, bendDeriv, max_eq_right (sub_nonpos.2 ht1)]; simp)
    have hbℓ' : ‖b (Φ z)‖ < ℓ := hLz.trans_lt ((div_lt_one hℓ).1 ht1)
    have ht0 : 0 ≤ t := div_nonneg ((norm_nonneg _).trans hLz) hℓ.le
    rw [indicator_of_mem (show z ∈ A' from ⟨hz, hzb, by simpa using hbℓ'⟩),
      (hG'.sqrt (hG0 z hz).ne').fderiv]
    have hnorm : ‖bendDeriv t • ℓ⁻¹ • D.comp m‖ ≤ 3 * M / ℓ * ‖deriv h z‖ := by
      have h1 : max (1 - t) 0 ^ 2 ≤ 1 :=
        pow_le_one₀ (le_max_right _ _) (max_le (by linarith) zero_le_one)
      have h2 : ‖D.comp m‖ ≤ M * ‖deriv h z‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hLM (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _) (norm_nonneg _) hM.le)
      rw [norm_smul, norm_smul, norm_inv, Real.norm_eq_abs ℓ, abs_of_pos hℓ, Real.norm_eq_abs,
        bendDeriv, abs_of_nonneg (by positivity)]
      calc 3 * max (1 - t) 0 ^ 2 * (ℓ⁻¹ * ‖D.comp m‖) ≤ 3 * 1 * (ℓ⁻¹ * (M * ‖deriv h z‖)) := by
            gcongr
        _ = _ := by ring
    set s := ‖h z - e (Φ c)‖ / (M * ℓ)
    have hs0 : 0 < ‖h z - e (Φ c)‖ := norm_pos_iff.2 (sub_ne_zero.2 fun he =>
      hne z hz (hΦ.bijOn.injOn (ball_subset_closedBall hz) hcb (e.injOn (hbW hzb).2
        (mem_extChartAt_source _) he)))
    have hMℓ : 0 < M * ℓ := mul_pos hM hℓ
    have hs : s ≤ G z := by
      refine le_trans (le_min ?_ ?_) (hGmin z (ball_subset_closedBall hz) hzb)
      · rw [div_le_div_iff₀ hMℓ hℓ, ← dist_eq_norm]
        calc dist (h z) (e (Φ c)) * ℓ ≤ M * ‖b (Φ z)‖ * ℓ := mul_le_mul_of_nonneg_right hdist hℓ.le
          _ = _ := by ring
      · rw [div_le_one hMℓ, ← dist_eq_norm]
        exact hdist.trans (mul_le_mul_of_nonneg_left hbℓ'.le hM.le)
    have hs0' : 0 < s := div_pos hs0 hMℓ
    have hpow : (s * √s)⁻¹ = ‖h z - e (Φ c)‖ ^ (-(3 / 2) : ℝ) / (M * ℓ) ^ (-(3 / 2) : ℝ) := by
      rw [← Real.div_rpow hs0.le hMℓ.le, Real.rpow_neg hs0'.le, Real.sqrt_eq_rpow,
        ← Real.rpow_one_add' hs0'.le (by norm_num)]
      norm_num
    have hGs0 := hG0 z hz
    calc ‖(1 / (2 * √(G z))) • bendDeriv t • ℓ⁻¹ • D.comp m‖ ^ 2 / w z
        = ‖bendDeriv t • ℓ⁻¹ • D.comp m‖ ^ 2 / 4 / (G z * √(G z)) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, div_pow, mul_pow,
            Real.sq_sqrt hGs0.le]
          simp only [w]
          field_simp
          ring
      _ ≤ (3 * M / ℓ * ‖deriv h z‖) ^ 2 / 4 / (s * √s) := by gcongr
      _ = _ := by
          rw [div_eq_mul_inv _ (s * √s), hpow]
          ring
  · have hzb : Φ z ∉ b.source := fun hzb =>
      hzO ((hbW hzb).1 z (ball_subset_closedBall hz) rfl)
    simp only [w, G, if_neg hzb, Real.sqrt_one]

end FurtherProofs.BorderedCells
