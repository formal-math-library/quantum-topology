/-
The inverse of the norm of an even map of the disc is not integrable over a sector.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Even maps of a disc and sectors

Let `W` be an even map of a disc, twice differentiable, with `W 0 = 0` and no other zero, that takes
discs round zero to open sets.  Then `1 / |W|` is not integrable over the points that `W` takes to a
given sector at zero.  The reason is that the curve `|η| = s` goes through every ray of the sector,
while it takes a time of order `|W| / s` for a change of the angle by one, since the derivative
of `W` vanishes at zero.

## Main result

* `FurtherNotions.HitchinFormula.not_integrableOn_inv_norm`
-/

open Complex Metric Set Filter MeasureTheory
open scoped Topology ENNReal

namespace FurtherNotions.HitchinFormula

/-- A bound for a determinant of a real linear map of the plane by bounds of its two parts. -/
theorem abs_det_le {A : ℂ →L[ℝ] ℂ} {a b : ℝ} (ha : ∀ v, |(A v).re| ≤ a * ‖v‖)
    (hb : ∀ v, |(A v).im| ≤ b * ‖v‖) : |A.det| ≤ 2 * (a * b) := by
  have hdet : A.det = (A 1).re * (A I).im - (A I).re * (A 1).im := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  have h1 := ha 1
  have h2 := ha I
  have h3 := hb 1
  have h4 := hb I
  rw [norm_one, mul_one] at h1 h3
  rw [norm_I, mul_one] at h2 h4
  have h0 : 0 ≤ a := (abs_nonneg _).trans h1
  calc |A.det| ≤ |(A 1).re| * |(A I).im| + |(A I).re| * |(A 1).im| := by
        rw [hdet, ← abs_mul, ← abs_mul]
        exact abs_sub _ _
    _ ≤ a * b + a * b := by gcongr
    _ = 2 * (a * b) := by ring

/-- If the image of a disc is open and bounded, the image of its boundary meets every ray at the
value of the centre. -/
theorem exists_norm_eq_smul {W : ℂ → ℂ} {R s : ℝ} (hs : 0 < s)
    (hW : ContinuousOn W (closedBall 0 s)) (hWR : MapsTo W (ball 0 s) (ball 0 R)) (hW0 : W 0 = 0)
    (hopen : IsOpen (W '' ball 0 s)) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ η, ‖η‖ = s ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ W η = ρ • u := by
  by_contra! H
  have hc : Continuous fun ρ : ℝ => ρ • u := by fun_prop
  have hclosed : IsClosed (W '' closedBall 0 s) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hW).isClosed
  have hsub : Ici (0 : ℝ) ⊆ (fun ρ : ℝ => ρ • u) ⁻¹' (W '' ball 0 s) := by
    refine isPreconnected_Ici.subset_left_of_subset_union (hopen.preimage hc)
      (hclosed.isOpen_compl.preimage hc) ?_ ?_ ⟨0, self_mem_Ici, 0, mem_ball_self hs, by simp [hW0]⟩
    · exact disjoint_left.2 fun ρ h h' => h' (image_mono ball_subset_closedBall h)
    · intro ρ hρ
      by_cases h : ρ • u ∈ W '' closedBall 0 s
      · obtain ⟨η, hη, e⟩ := h
        refine .inl ⟨η, ?_, e⟩
        rw [mem_ball_zero_iff]
        exact (mem_closedBall_zero_iff.1 hη).lt_of_ne fun h => H η h ρ hρ e
      · exact .inr h
  obtain ⟨η, hη, e⟩ := hsub (abs_nonneg R)
  have := mem_ball_zero_iff.1 (hWR hη)
  rw [e, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_abs] at this
  exact absurd this (le_abs_self R).not_gt

/-- The derivative of an even map is at most of the order of the distance to zero. -/
theorem exists_norm_fderiv_le {W : ℂ → ℂ} (hW : ContDiffAt ℝ 2 W 0)
    (heven : ∀ᶠ η in 𝓝 0, W (-η) = W η) :
    ∃ C > 0, ∀ᶠ η in 𝓝 0, ‖fderiv ℝ W η‖ ≤ C * ‖η‖ := by
  have h0 : fderiv ℝ W 0 = 0 := by
    have h : fderiv ℝ (fun η => W (-η)) 0 = fderiv ℝ W 0 := EventuallyEq.fderiv_eq heven
    have h' := fderiv_comp_smul (f := W) (x := 0) (-1 : ℝ)
    simp only [neg_smul, one_smul, neg_zero] at h'
    exact ContinuousLinearMap.ext fun v =>
      self_eq_neg.1 (congrArg (fun A : ℂ →L[ℝ] ℂ => A v) (h.symm.trans h'))
  have hd : DifferentiableAt ℝ (fderiv ℝ W) 0 :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨C, hC, h⟩ := hd.isBigO_sub.exists_pos
  exact ⟨C, hC, by simpa [h0] using h.bound⟩

/-- The determinant of the coordinates `log |η|²` and `arg (V η)`. -/
theorem abs_det_fderiv_log_arg_le {V : ℂ → ℂ} {η : ℂ} {C : ℝ} (hV : DifferentiableAt ℝ V η)
    (h : V η ∈ slitPlane) (hC : ‖fderiv ℝ V η‖ ≤ C * ‖η‖) (hη : η ≠ 0) :
    let F := fun η => equivRealProdCLM.symm (Real.log (‖η‖ ^ 2), (log (V η)).im)
    DifferentiableAt ℝ F η ∧ |(fderiv ℝ F η).det| ≤ 4 * C * ‖V η‖⁻¹ := by
  intro F
  have hn : ‖η‖ ≠ 0 := norm_ne_zero_iff.2 hη
  have h1 := (hasStrictFDerivAt_norm_sq η).hasFDerivAt.log (pow_ne_zero 2 hn)
  have h2 := (imCLM.hasFDerivAt.comp η
    (((hasStrictDerivAt_log h).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp η hV.hasFDerivAt))
  have hF : HasFDerivAt F _ η := equivRealProdCLM.symm.hasFDerivAt.comp η (h1.prodMk h2)
  refine ⟨hF.differentiableAt, ?_⟩
  rw [hF.fderiv]
  refine (abs_det_le (a := 2 * ‖η‖⁻¹) (b := C * ‖η‖ * ‖V η‖⁻¹)
    (fun v => ?_) fun v => ?_).trans_eq ?_
  · change |(‖η‖ ^ 2)⁻¹ * (2 • inner ℝ η v)| ≤ _
    rw [abs_mul, abs_nsmul, abs_of_nonneg (by positivity), nsmul_eq_mul]
    calc (‖η‖ ^ 2)⁻¹ * (2 * |inner ℝ η v|) ≤ (‖η‖ ^ 2)⁻¹ * (2 * (‖η‖ * ‖v‖)) := by
          gcongr
          exact abs_real_inner_le_norm η v
      _ = 2 * ‖η‖⁻¹ * ‖v‖ := by field_simp
  · change |(fderiv ℝ V η v * (V η)⁻¹).im| ≤ _
    refine (abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_inv, mul_right_comm]
    gcongr
    exact (fderiv ℝ V η).le_of_opNorm_le hC v
  · field_simp
    ring

/-- A half strip of the plane has infinite area. -/
theorem volume_Iio_reProdIm_Ioo (a : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    volume (Iio a ×ℂ Ioo (-τ) τ) = ∞ := by
  have h := volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Iio.prod measurableSet_Ioo (s := Iio a) (t := Ioo (-τ) τ)).nullMeasurableSet
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Iio, Real.volume_Ioo,
    ENNReal.top_mul (by simpa using hτ)] at h
  exact h

/-- **The inverse of the norm of an even map is not integrable over a sector.** -/
theorem not_integrableOn_inv_norm {W : ℂ → ℂ} {R r σ : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (hW : ContDiffOn ℝ 2 W (ball 0 r)) (hWR : MapsTo W (ball 0 r) (ball 0 R)) (hW0 : W 0 = 0)
    (heven : ∀ η ∈ ball (0 : ℂ) r, W (-η) = W η) (hinj : ∀ η ∈ ball (0 : ℂ) r, W η = 0 → η = 0)
    (hopen : ∀ s ∈ Ioo 0 r, IsOpen (W '' ball 0 s)) {e : ℂ} (he : ‖e‖ = 1) :
    ¬ IntegrableOn (fun η => ‖W η‖⁻¹)
      (ball 0 r ∩ {η | |(W η / e).im| < σ * (W η / e).re}) := by
  intro hi
  have hat : ∀ η ∈ ball (0 : ℂ) r, ContDiffAt ℝ 2 W η := fun η hη =>
    hW.contDiffAt (isOpen_ball.mem_nhds hη)
  obtain ⟨C, hC, hev⟩ := exists_norm_fderiv_le (hat 0 (mem_ball_self hr))
    (eventually_of_mem (ball_mem_nhds 0 hr) heven)
  obtain ⟨δ, hδ, hδr, hδC⟩ : ∃ δ > 0, δ ≤ r ∧ ∀ η ∈ ball (0 : ℂ) δ, ‖fderiv ℝ W η‖ ≤ C * ‖η‖ := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 hev
    exact ⟨min δ r, lt_min hδ hr, min_le_right _ _, fun η hη =>
      h η (ball_subset_ball (min_le_left _ _) hη)⟩
  obtain ⟨τ, hτ, hτπ, hτσ⟩ : ∃ τ > 0, τ ≤ Real.pi ∧
      ∀ θ, |θ| < τ → |Real.sin θ| < σ * Real.cos θ := by
    have h : ∀ᶠ θ in 𝓝 (0 : ℝ), |Real.sin θ| < σ * Real.cos θ :=
      (by fun_prop : Continuous fun θ => |Real.sin θ|).continuousAt.eventually_lt
        (by fun_prop : Continuous fun θ => σ * Real.cos θ).continuousAt (by simpa using hσ)
    obtain ⟨τ, hτ, h⟩ := Metric.eventually_nhds_iff_ball.1 h
    exact ⟨min τ Real.pi, lt_min hτ Real.pi_pos, min_le_right _ _, fun θ hθ =>
      h θ (by simpa using hθ.trans_le (min_le_left _ _))⟩
  set V : ℂ → ℂ := fun η => W η / e with hV
  have hVn (η : ℂ) : ‖V η‖ = ‖W η‖ := by rw [hV, norm_div, he, div_one]
  have hVd : ∀ η ∈ ball (0 : ℂ) r, DifferentiableAt ℝ V η := fun η hη =>
    ((hat η hη).differentiableAt (by norm_num)).mul_const e⁻¹
  have hVC : ∀ η ∈ ball (0 : ℂ) δ, ‖fderiv ℝ V η‖ ≤ C * ‖η‖ := fun η hη => by
    have hd := (hat η (ball_subset_ball hδr hη)).differentiableAt (by norm_num)
    have : fderiv ℝ V η = e⁻¹ • fderiv ℝ W η := by
      simp only [hV, div_eq_mul_inv]
      exact fderiv_mul_const hd _
    rw [this]
    refine (norm_smul_le _ _).trans ?_
    rw [norm_inv, he, inv_one, one_mul]
    exact hδC η hη
  set A := ball 0 δ ∩ {η | |(V η).im| < σ * (V η).re}
  have hAo : IsOpen A := by
    have hc : ContinuousOn V (ball 0 δ) := fun η hη =>
      (hVd η (ball_subset_ball hδr hη)).continuousAt.continuousWithinAt
    have ho : IsOpen {z : ℂ | |z.im| < σ * z.re} := isOpen_lt (by fun_prop) (by fun_prop)
    exact hc.isOpen_inter_preimage isOpen_ball ho
  have hre : ∀ η ∈ A, 0 < (V η).re := fun η hη =>
    pos_of_mul_pos_right ((abs_nonneg _).trans_lt hη.2) hσ.le
  have hne : ∀ η ∈ A, η ≠ 0 := by
    rintro _ hη rfl
    simpa [hV, hW0] using hre _ hη
  set F : ℂ → ℂ := fun η => equivRealProdCLM.symm (Real.log (‖η‖ ^ 2), (log (V η)).im)
  have key : ∀ η ∈ A, DifferentiableAt ℝ F η ∧ |(fderiv ℝ F η).det| ≤ 4 * C * ‖W η‖⁻¹ :=
    fun η hη => hVn η ▸ abs_det_fderiv_log_arg_le (hVd η (ball_subset_ball hδr hη.1))
      (.inl (hre η hη)) (hVC η hη.1) (hne η hη)
  have hsub : Iio (Real.log (δ ^ 2)) ×ℂ Ioo (-τ) τ ⊆ F '' A := by
    rintro z ⟨hz, hz'⟩
    have hz' := abs_lt.2 hz'
    have hs : Real.exp (z.re / 2) < δ := by
      rw [← Real.lt_log_iff_exp_lt hδ]
      have : z.re < Real.log (δ ^ 2) := hz
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have hsr := hs.trans_le hδr
    obtain ⟨η, hη, ρ, hρ, hη'⟩ := exists_norm_eq_smul (W := W) (R := R) (Real.exp_pos (z.re / 2))
      (fun η hη => (hat η (closedBall_subset_ball hsr hη)).continuousAt.continuousWithinAt)
      (hWR.mono_left (ball_subset_ball hsr.le)) hW0 (hopen _ ⟨Real.exp_pos _, hsr⟩)
      (u := e * (cos z.im + sin z.im * I)) (by rw [norm_mul, he, norm_cos_add_sin_mul_I, one_mul])
    have hVη : V η = ρ * (cos z.im + sin z.im * I) := by
      have : e ≠ 0 := norm_ne_zero_iff.1 (he ▸ one_ne_zero)
      simp only [hV, hη', real_smul]
      field_simp
    have hρ : 0 < ρ := hρ.lt_of_ne' fun h => by
      have h0 := hinj η (by rw [mem_ball_zero_iff, hη]; exact hsr) (by simp [hη', h])
      rw [h0, norm_zero] at hη
      exact (Real.exp_pos _).ne hη
    refine ⟨η, ⟨by rwa [mem_ball_zero_iff, hη], ?_⟩, ?_⟩
    · have := hτσ z.im hz'
      have h1 : (V η).re = ρ * Real.cos z.im := by
        simp [hVη, cos_ofReal_re]
      have h2 : (V η).im = ρ * Real.sin z.im := by
        simp [hVη, sin_ofReal_re]
      change |(V η).im| < σ * (V η).re
      rw [h1, h2, abs_mul, abs_of_pos hρ, mul_left_comm]
      gcongr
    · refine Complex.ext ?_ ?_
      · change Real.log (‖η‖ ^ 2) = z.re
        rw [hη, Real.log_pow, Real.log_exp]
        push_cast
        ring
      · change (log (V η)).im = z.im
        rw [log_im, hVη, arg_mul_cos_add_sin_mul_I hρ]
        exact ⟨by linarith [(abs_lt.1 hz').1], by linarith [(abs_lt.1 hz').2]⟩
  have h1 : volume (F '' A) ≤ ∫⁻ η in A, ENNReal.ofReal |(fderiv ℝ F η).det| :=
    addHaar_image_le_lintegral_abs_det_fderiv volume hAo.measurableSet fun η hη =>
      (key η hη).1.hasFDerivAt.hasFDerivWithinAt
  have h2 : ∫⁻ η in A, ENNReal.ofReal |(fderiv ℝ F η).det| ≤
      ∫⁻ η in A, ENNReal.ofReal (4 * C * ‖W η‖⁻¹) :=
    setLIntegral_mono' hAo.measurableSet fun η hη => ENNReal.ofReal_le_ofReal (key η hη).2
  have h3 : ∫⁻ η in A, ENNReal.ofReal (4 * C * ‖W η‖⁻¹) < ∞ :=
    ((hi.mono_set (inter_subset_inter_left _ (ball_subset_ball hδr))).const_mul _).lintegral_lt_top
  exact ((volume_Iio_reProdIm_Ioo _ hτ).symm.le.trans
    ((measure_mono hsub).trans (h1.trans h2))).not_gt h3

end FurtherNotions.HitchinFormula
