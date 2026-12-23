/-
The ball filling the complement of the 0-framed Hopf handlebody in `S² × S²`.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Lasagna.SphereSquare.Handlebody.Charts
import Canon.Lemmas.Lasagna.SphereSquare.Handlebody.Gauge

/-!
# The ball of the complement

In the chart `(1/z, 1/w)` the set below the gauge is star shaped with smooth gauge, so it is the
image of the open unit ball by a diffeomorphism of `ℝ⁴`, linear near the origin and radial.

## Main definitions and results

* `Lasagna.SphereSquare.Handlebody.farChart`, `Lasagna.SphereSquare.Handlebody.farGauge`.
* `Lasagna.SphereSquare.Handlebody.fill`: the radial diffeomorphism.
* `Lasagna.SphereSquare.Handlebody.exists_complementBall`: the ball of `S² × S²`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter Module Real

noncomputable section

namespace Lasagna.SphereSquare.Handlebody

/-- The chart `(1/z, 1/w)` on four-space. -/
def farChart (x : EuclideanSpace ℝ (Fin 4)) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  fibreEndChart (complexCoords x)

/-- The gauge on four-space. -/
def farGauge (x : EuclideanSpace ℝ (Fin 4)) : ℝ := gauge (complexCoords x)

/-- The cutoff, `0` up to `1/4` and `1` from `1` on. -/
def cut (r : ℝ) : ℝ := smoothTransition ((r - 1 / 4) * (4 / 3))

/-- The radial factor of the filling map. -/
def fillFactor (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  c + cut ‖x‖ * (farGauge x * ‖x‖ - c)

/-- The radial filling map. -/
def fill (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) := fillFactor c x • x

/-- The chart is smooth. -/
theorem contMDiff_farChart : ContMDiff (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞ farChart :=
  contMDiff_fibreEndChart.comp complexCoords.contDiff.contMDiff

/-- The chart is injective. -/
theorem injective_farChart : Injective farChart :=
  fibreEndChart_injective.comp complexCoords.injective

/-- The differential of the chart is bijective. -/
theorem bijective_mfderiv_farChart (x : EuclideanSpace ℝ (Fin 4)) :
    Bijective (mfderiv (𝓡 4) ((𝓡 2).prod (𝓡 2)) farChart x) := by
  rw [show farChart = fibreEndChart ∘ complexCoords from rfl,
    mfderiv_comp x (contMDiff_fibreEndChart.mdifferentiableAt (by simp))
      complexCoords.differentiableAt.mdifferentiableAt]
  refine ((isLocalDiffeomorph_fibreEndChart _).mfderivToContinuousLinearEquiv
    (by simp)).bijective.comp ?_
  rw [mfderiv_eq_fderiv, complexCoords.fderiv]
  exact complexCoords.bijective

/-- The gauge is smooth off the origin. -/
theorem contDiffAt_farGauge {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ farGauge x :=
  (contDiffAt_gauge fun h => hx (complexCoords.injective (h.trans (map_zero _).symm))).comp x
    complexCoords.contDiff.contDiffAt

/-- The gauge is positive off the origin. -/
theorem farGauge_pos {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) : 0 < farGauge x :=
  gauge_pos fun h => hx (complexCoords.injective (h.trans (map_zero _).symm))

/-- The gauge of a scaled point. -/
theorem farGauge_smul {k : ℝ} (hk : 0 < k) (x : EuclideanSpace ℝ (Fin 4)) :
    farGauge (k • x) = farGauge x / k := by
  rw [farGauge, map_smul, gauge_smul hk, farGauge]

/-- The gauge times the norm is constant on rays. -/
theorem farGauge_mul_norm_smul {k : ℝ} (hk : 0 < k) (x : EuclideanSpace ℝ (Fin 4)) :
    farGauge (k • x) * ‖k • x‖ = farGauge x * ‖x‖ := by
  rw [farGauge_smul hk, norm_smul, Real.norm_of_nonneg hk.le]
  field_simp

/-- The gauge times the norm has a positive lower bound. -/
theorem exists_farGauge_bound :
    ∃ c, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 → c ≤ farGauge x * ‖x‖ := by
  have hne : ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, u ≠ 0 := fun u hu h => by
    simp [h] at hu
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (fun v hv => ((contDiffAt_farGauge (hne v hv)).continuousAt).continuousWithinAt)
  refine ⟨farGauge u, farGauge_pos (hne u hu), fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h : farGauge u ≤ farGauge (‖x‖⁻¹ • x) := hmin (mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']))
  rwa [farGauge_smul (inv_pos.2 hn), div_inv_eq_mul] at h

/-- The cutoff is smooth. -/
theorem contDiff_cut : ContDiff ℝ ∞ cut :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)

/-- The cutoff increases. -/
theorem monotone_cut : Monotone cut := fun a b h => smoothTransition.monotone (by linarith)

/-- The cutoff vanishes up to `1/4`. -/
theorem cut_eq_zero {r : ℝ} (h : r ≤ 1 / 4) : cut r = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The cutoff is `1` from `1` on. -/
theorem cut_eq_one {r : ℝ} (h : 1 ≤ r) : cut r = 1 :=
  smoothTransition.one_of_one_le (by linarith)

variable {c : ℝ} (hc0 : 0 < c)
  (hc : ∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 → c ≤ farGauge x * ‖x‖)

include hc0 hc in
/-- The factor is positive. -/
theorem fillFactor_pos (x : EuclideanSpace ℝ (Fin 4)) : 0 < fillFactor c x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rwa [fillFactor, norm_zero, cut_eq_zero (by norm_num), zero_mul, add_zero]
  · exact lt_of_lt_of_le hc0
      (le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.2 (hc x hx))))

/-- The factor is smooth. -/
theorem contDiff_fillFactor : ContDiff ℝ ∞ (fillFactor c) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · refine contDiffAt_const (c := c) |>.congr_of_eventuallyEq ?_
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4))
      (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
    rw [fillFactor, cut_eq_zero (mem_closedBall_zero_iff.1 hy), zero_mul, add_zero]
  · exact contDiffAt_const.add ((contDiff_cut.contDiffAt.comp x (contDiffAt_norm ℝ hx)).mul
      (((contDiffAt_farGauge hx).mul (contDiffAt_norm ℝ hx)).sub contDiffAt_const))

/-- The filling map is smooth. -/
theorem contDiff_fill : ContDiff ℝ ∞ (fill c) := contDiff_fillFactor.smul contDiff_id

/-- The factor on a ray. -/
theorem fillFactor_smul {k : ℝ} (hk : 0 < k) (x : EuclideanSpace ℝ (Fin 4)) :
    fillFactor c (k • x) = c + cut (k * ‖x‖) * (farGauge x * ‖x‖ - c) := by
  rw [fillFactor, farGauge_mul_norm_smul hk, norm_smul, Real.norm_of_nonneg hk.le]

include hc0 hc in
/-- The filling map is injective. -/
theorem injective_fill : Injective (fill c) := by
  intro x y h
  have hx := fillFactor_pos hc0 hc x
  have hy := fillFactor_pos hc0 hc y
  set k := fillFactor c y / fillFactor c x with hk
  have hk0 : 0 < k := div_pos hy hx
  have hxy : x = k • y := by
    rw [fill, fill] at h
    rw [hk, div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hx.ne', one_smul]
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [hxy, smul_zero]
  have e : k * fillFactor c x = fillFactor c y := div_mul_cancel₀ _ hx.ne'
  rw [hxy, fillFactor_smul hk0, fillFactor] at e
  rw [hxy, fillFactor_smul hk0] at hx
  rw [fillFactor] at hy
  have hT := sub_nonneg.2 (hc y hy0)
  have hn := norm_nonneg y
  rcases lt_trichotomy k 1 with h1 | h1 | h1
  · have := mul_le_mul_of_nonneg_right
      (monotone_cut (show k * ‖y‖ ≤ ‖y‖ by nlinarith)) hT
    nlinarith
  · rw [hxy, h1, one_smul]
  · have := mul_le_mul_of_nonneg_right
      (monotone_cut (show ‖y‖ ≤ k * ‖y‖ by nlinarith)) hT
    nlinarith

include hc0 hc in
/-- The differential of the filling map is bijective. -/
theorem bijective_fderiv_fill (x : EuclideanSpace ℝ (Fin 4)) :
    Bijective (fderiv ℝ (fill c) x) := by
  refine bijective_of_ker _ fun v hv => ?_
  have hl := fillFactor_pos hc0 hc x
  have hd : HasFDerivAt (fill c) _ x :=
    ((contDiff_fillFactor.differentiable (by simp) x).hasFDerivAt).smul (hasFDerivAt_id x)
  set D := fderiv ℝ (fillFactor c) x with hD
  have hv' : fillFactor c x • v + D v • x = 0 := by
    rw [hd.fderiv] at hv
    simpa using hv
  set a : ℝ := -(D v / fillFactor c x) with ha
  have hva : v = a • x := by
    have e := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => (fillFactor c x)⁻¹ • w) hv'
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hl.ne', one_smul, smul_zero] at e
    rw [eq_neg_of_add_eq_zero_left e, ha, div_eq_inv_mul, neg_smul]
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using hva
  set T := farGauge x * ‖x‖ with hT
  have hl1 : HasDerivAt (fun t : ℝ => 1 + t * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1
  have hline : HasDerivAt (fun t : ℝ => (1 + t * a) • x) v 0 :=
    (hl1.smul_const x).congr_deriv hva.symm
  have h1 : HasDerivAt (fun t : ℝ => fillFactor c ((1 + t * a) • x)) (D v) 0 :=
    (contDiff_fillFactor.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
      (by simp)
  have hcut : HasDerivAt cut (deriv cut ‖x‖) ‖x‖ :=
    (contDiff_cut.differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => fillFactor c ((1 + t * a) • x))
      (deriv cut ‖x‖ * (a * ‖x‖) * (T - c)) 0 := by
    refine (((HasDerivAt.comp_of_eq (h₂ := cut) 0 hcut (hl1.mul_const ‖x‖) (by simp)).mul_const
      (T - c)).const_add c).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hl1.continuousAt
      (show (0 : ℝ) < 1 + 0 * a by norm_num)] with t ht
    exact fillFactor_smul ht x
  have hDv := h1.unique h2
  have hd0 : 0 ≤ deriv cut ‖x‖ := monotone_cut.deriv_nonneg
  have hTc := sub_nonneg.2 (hc x hx)
  have hkey : (fillFactor c x * a + D v) = 0 := by
    rw [ha]
    field_simp
    ring
  rw [hDv] at hkey
  have hpos : 0 < fillFactor c x + deriv cut ‖x‖ * ‖x‖ * (T - c) := by positivity
  have ha0 : a = 0 := by
    refine (mul_eq_zero.1 (show a * (fillFactor c x + deriv cut ‖x‖ * ‖x‖ * (T - c)) = 0 by
      linear_combination hkey)).resolve_right hpos.ne'
  rw [hva, ha0, zero_smul]

include hc0 hc in
/-- The image of the open unit ball is the set below the gauge. -/
theorem image_fill_ball :
    fill c '' ball 0 1 = {P | P = 0 ∨ 1 < farGauge P} := by
  ext P
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl (smul_zero _)
    refine Or.inr ?_
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hn1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    have hl := fillFactor_pos hc0 hc x
    rw [fill, farGauge_smul hl, one_lt_div hl, fillFactor]
    have h1 := smoothTransition.le_one ((‖x‖ - 1 / 4) * (4 / 3))
    have h2 : cut ‖x‖ * (farGauge x * ‖x‖ - c) ≤ farGauge x * ‖x‖ - c :=
      mul_le_of_le_one_left (sub_nonneg.2 (hc x hx0)) h1
    have h3 := mul_lt_mul_of_pos_left hn1 (farGauge_pos hx0)
    linarith
  · intro hP
    rcases eq_or_ne P 0 with rfl | hP0
    · exact ⟨0, mem_ball_self one_pos, smul_zero _⟩
    have hg : 1 < farGauge P := hP.resolve_left hP0
    have hn : 0 < ‖P‖ := norm_pos_iff.2 hP0
    set T := farGauge P * ‖P‖ with hT
    have hPT : ‖P‖ < T := lt_mul_of_one_lt_left hn hg
    have hcont : ContinuousOn (fun k : ℝ => k * (c + cut k * (T - c))) (Icc 0 1) :=
      (continuous_id.mul (continuous_const.add
        (contDiff_cut.continuous.mul continuous_const))).continuousOn
    obtain ⟨k, hk, hkP⟩ := intermediate_value_Icc zero_le_one hcont
      (show ‖P‖ ∈ Icc _ _ from ⟨by simp, by rw [cut_eq_one le_rfl]; simpa using hPT.le⟩)
    simp only at hkP
    have hk0 : 0 < k := lt_of_le_of_ne hk.1 fun h => by
      rw [← h, zero_mul] at hkP
      exact hn.ne hkP
    have hk1 : k < 1 := lt_of_le_of_ne hk.2 fun h => by
      rw [h, cut_eq_one le_rfl] at hkP
      linarith
    refine ⟨(k / ‖P‖) • P, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hn.ne']
      exact hk1
    · rw [fill, fillFactor_smul (div_pos hk0 hn), div_mul_cancel₀ _ hn.ne', ← hT, smul_smul,
        mul_div_assoc', mul_comm _ k, hkP, div_self hn.ne', one_smul]

/-- **The chart carries the complex orientation to the product orientation.** -/
theorem preservesAt_farChart (p : EuclideanSpace ℝ (Fin 4)) :
    (Manifold.Orientation.euclidean 4).PreservesAt productOrientation farChart p := by
  set J : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun x =>
    complexCoords.symm ((complexCoords x).1⁻¹, (complexCoords x).2⁻¹) with hJ
  set x₁ := complexCoords.symm ((1 : ℂ), (1 : ℂ)) with hx₁
  have h0 : HasFDerivAt (fun z : ℂ => z⁻¹) ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℂ) 1 := by
    refine ((hasFDerivAt_inv (𝕜 := ℂ) one_ne_zero).restrictScalars ℝ).congr_fderiv ?_
    ext v; simp
  have hJd : HasFDerivAt J ((-1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) x₁ := by
    have h1 : HasFDerivAt (fun z : ℂ × ℂ => (z.1⁻¹, z.2⁻¹)) _ ((1 : ℂ), (1 : ℂ)) :=
      (HasFDerivAt.comp (g := fun z : ℂ => z⁻¹) (f := Prod.fst) ((1 : ℂ), (1 : ℂ)) h0
        hasFDerivAt_fst).prodMk
      (HasFDerivAt.comp (g := fun z : ℂ => z⁻¹) (f := Prod.snd) ((1 : ℂ), (1 : ℂ)) h0
        hasFDerivAt_snd)
    have h2 : complexCoords x₁ = ((1 : ℂ), (1 : ℂ)) := complexCoords.apply_symm_apply _
    exact (complexCoords.symm.hasFDerivAt.comp x₁ ((h2.symm ▸ h1).comp x₁
      complexCoords.hasFDerivAt)).congr_fderiv (by
        ext v
        simp [← Prod.neg_mk])
  have hJp : (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
      J x₁ :=
    Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (mfderiv_eq_fderiv.trans hJd.fderiv) (by
        show 0 < LinearMap.det
          ((-1 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))
        rw [LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id]
        norm_num)
  have hfJ : (Manifold.Orientation.euclidean 4).PreservesAt productOrientation (farChart ∘ J)
      x₁ := by
    refine (preservesAt_productChart x₁).congr_of_eventuallyEq ?_
    have hne : ∀ᶠ x in 𝓝 x₁, (complexCoords x).1 ≠ 0 ∧ (complexCoords x).2 ≠ 0 :=
      ((continuous_fst.comp complexCoords.continuous).continuousAt.eventually_ne
        (by simp [hx₁])).and
        ((continuous_snd.comp complexCoords.continuous).continuousAt.eventually_ne (by simp [hx₁]))
    filter_upwards [hne] with x ⟨h1, h2⟩
    simp [productChart, farChart, fibreEndChart, hJ,
      spherePoint_eq_one (z := ((1 : ℂ), (complexCoords x).1⁻¹)) (inv_ne_zero h1),
      spherePoint_eq_one (z := ((1 : ℂ), (complexCoords x).2⁻¹)) (inv_ne_zero h2)]
  have h := Manifold.Orientation.PreservesAt.of_comp_right hJp hfJ
    (contMDiff_farChart.mdifferentiableAt (by simp)) hJd.differentiableAt.mdifferentiableAt
  exact Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
    (fun q _ => (contMDiff_farChart.of_le (by simp)).contMDiffAt)
    (fun q _ => bijective_mfderiv_farChart q) (mem_univ _) h (mem_univ p)

/-- **The ball of the complement.** -/
theorem exists_complementBall : ∃ φ : Ball productOrientation,
    φ.toFun '' ball 0 1 = farChart '' {P | P = 0 ∨ 1 < farGauge P} := by
  obtain ⟨c, hc0, hc⟩ := exists_farGauge_bound
  have hF : ContMDiff (𝓡 4) (𝓡 4) ∞ (fill c) := contDiff_fill.contMDiff
  have hbij : ∀ q, Bijective (mfderiv (𝓡 4) (𝓡 4) (fill c) q) := fun q => by
    rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_fill hc0 hc q
  have hpres : ∀ q, (Manifold.Orientation.euclidean 4).PreservesAt
      (Manifold.Orientation.euclidean 4) (fill c) q := fun q => by
    refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hF.of_le (by simp)).contMDiffAt) (fun y _ => hbij y) (mem_univ 0) ?_ (mem_univ q)
    have h0 : HasFDerivAt (fill c) (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) 0 := by
      refine ((hasFDerivAt_id _).const_smul c).congr_of_eventuallyEq ?_
      filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 4))
        (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy
      rw [fill, fillFactor, cut_eq_zero (mem_closedBall_zero_iff.1 hy), zero_mul, add_zero]
      rfl
    exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (mfderiv_eq_fderiv.trans h0.fderiv) (by
        simp [LinearMap.det_smul, pow_pos hc0])
  refine ⟨⟨farChart ∘ fill c, univ, isOpen_univ, subset_univ _,
    (contMDiff_farChart.comp hF).contMDiffOn,
    (injective_farChart.comp (injective_fill hc0 hc)).injOn, fun q _ => ?_,
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩, ?_⟩
  · exact (preservesAt_farChart _).comp (hpres q) (contMDiff_farChart.mdifferentiableAt (by simp))
      (hF.mdifferentiableAt (by simp))
  · rw [image_comp, image_fill_ball hc0 hc]

end Lasagna.SphereSquare.Handlebody

end
