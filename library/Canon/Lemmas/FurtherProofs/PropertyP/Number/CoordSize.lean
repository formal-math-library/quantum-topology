/-
The size of quotients by a twisted holomorphic form.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverField
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverForm
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverGrowth

/-!
# The size of quotients by a twisted holomorphic form

A bounded form `Re (F dx)` on the covering of the curve of genus two has a quotient by each of the
three twisted holomorphic forms, which is not bounded near the zeros of this form.  They are the
zeros of a product of two roots of the factors, and the product of the quotient with it is bounded.

## Main results

* `FurtherProofs.PropertyP.IsStableFrame.exists_norm_mul_coverForm_le`: the bound.
* `FurtherProofs.PropertyP.IsCoverField.exists_norm_formRe_le`: elements of the cokernel on the
  middle circles.
-/

open scoped Manifold Quaternion ContDiff Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic
open FurtherProofs.InstantonKnot (mdifferentiableAt_frameDeriv)
open Complex (I)

noncomputable section

namespace FurtherProofs.PropertyP

/-- If the values of three functions at a point span the complex numbers over the real ones, then
near the point a number is bounded by the real parts of its products with the values. -/
private theorem exists_norm_le_of_span {R : Type*} [TopologicalSpace R] {X : Fin 3 → R → ℂ} {r₀ : R}
    (hX : ∀ m, ContinuousAt (X m) r₀) (hs : ∀ z : ℂ, ∃ c : Fin 3 → ℝ, ∑ m, c m • X m r₀ = z) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ r in 𝓝 r₀, ∀ (F : ℂ) (K : ℝ), (∀ m, |(F * X m r).re| ≤ K) →
      ‖F‖ ≤ C * K := by
  have key (z : ℂ) : ∃ C, 0 ≤ C ∧ ∀ᶠ r in 𝓝 r₀, ∀ (F : ℂ) (K : ℝ), (∀ m, |(F * X m r).re| ≤ K) →
      |(F * z).re| ≤ C * K + ‖F‖ / 4 := by
    obtain ⟨c, hc⟩ := hs z
    have h1 : Tendsto (fun r => ∑ m, c m • X m r) (𝓝 r₀) (𝓝 z) := by
      rw [← hc]
      exact tendsto_finsetSum _ fun m _ => (hX m).const_smul (c m)
    refine ⟨∑ m, |c m|, Finset.sum_nonneg fun m _ => abs_nonneg _, ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 h1 (1 / 4) (by norm_num)] with r hr F K hF
    rw [dist_eq_norm] at hr
    have h2 : F * z = ∑ m, c m • (F * X m r) - F * (∑ m, c m • X m r - z) := by
      rw [mul_sub, Finset.mul_sum]
      simp only [mul_smul_comm]
      ring
    rw [h2, Complex.sub_re, Complex.re_sum]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [Complex.smul_re, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hF m) (abs_nonneg _)
    · refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      nlinarith [norm_nonneg F]
  obtain ⟨C, hC, h1⟩ := key 1
  obtain ⟨D, hD, h2⟩ := key Complex.I
  refine ⟨2 * (C + D), by positivity, ?_⟩
  filter_upwards [h1, h2] with r h1 h2 F K hF
  have h3 := h1 F K hF
  have h4 := h2 F K hF
  rw [mul_one] at h3
  rw [Complex.mul_I_re, abs_neg] at h4
  linarith [Complex.norm_le_abs_re_add_abs_im F]

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- A coefficient of the coordinate is bounded by the real parts of the products with its
derivatives, times the derivative in a chart. -/
private theorem IsStableFrame.exists_norm_mul_deriv_le (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (r₀ : Curve 2) : ∃ C, 0 ≤ C ∧ ∀ᶠ r in 𝓝 r₀, r ∈ piece false → ∀ (F : ℂ) (K : ℝ),
      (∀ m, |(F * frameDeriv u m (fun r => (coords false r).1) r).re| ≤ K) → ‖F‖ *
        ‖deriv (fun z => (coords false ((chartAt ℂ r₀).symm z)).1) (chartAt ℂ r₀ r)‖ ≤ C * K := by
  set φ := chartAt ℂ r₀
  have hφ := chart_mem_atlas ℂ r₀
  have hr : r₀ ∈ φ.source := mem_chart_source ℂ r₀
  have hd : ∀ r ∈ φ.source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ r := fun r hr =>
    mdifferentiableAt_atlas hφ hr
  have h0 : mfderiv 𝓘(ℂ) 𝓘(ℂ) φ r₀ ≠ 0 := mfderiv_ne_zero_of_section (x := φ) (c := φ.symm)
    (z := φ r₀) (by rw [φ.left_inv hr]; exact hd r₀ hr)
    (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) hφ (φ.map_source hr)) (by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hr)] with z hz using φ.right_inv hz) |>
        fun h => by rwa [φ.left_inv hr] at h
  obtain ⟨C, hC, h1⟩ := exists_norm_le_of_span (X := fun m => frameDeriv u m φ) (r₀ := r₀)
    (fun m => (mdifferentiableAt_frameDeriv (hn.contMDiff_tangent m r₀)
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas r₀) hr)).continuousAt)
    (exists_sum_smul_frameDeriv_eq (hn.exists_eq r₀) (hd r₀ hr) h0)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h1, φ.open_source.mem_nhds hr] with r h1 hrs hrp F K hF
  rw [← norm_mul]
  refine h1 _ K fun m => ?_
  have h2 : DifferentiableAt ℂ (fun z => (coords false (φ.symm z)).1) (φ r) :=
    ((differentiableOn_coords_symm hφ false).differentiableAt
      ((φ.isOpen_inter_preimage_symm (isOpen_piece false)).mem_nhds
        ⟨φ.map_source hrs, by rwa [mem_preimage, φ.left_inv hrs]⟩)).fst
  have h3 : (fun r => (coords false r).1) =ᶠ[𝓝 r] fun r => (coords false (φ.symm (φ r))).1 := by
    filter_upwards [φ.open_source.mem_nhds hrs] with q hq
    rw [φ.left_inv hq]
  have h4 := hF m
  rw [frameDeriv, h3.mfderiv_eq] at h4
  rw [mul_assoc, ← frameDeriv_comp_holomorphic h2 (hd r hrs)]
  exact h4

/-- The third coordinate is at most as big as the derivative of the first one in a chart. -/
private theorem exists_mul_norm_snd_le {g : ℕ} {r₀ : Curve g} (h : r₀ ∈ piece false) :
    ∃ c > 0, ∀ᶠ r in 𝓝 r₀, c * ‖(coords false r).2‖ ≤
      ‖deriv (fun z => (coords false ((chartAt ℂ r₀).symm z)).1) (chartAt ℂ r₀ r)‖ := by
  by_cases hy : (coords false r₀).2 = 0
  · exact exists_le_deriv_fst h hy
  set φ := chartAt ℂ r₀
  have hφ := chart_mem_atlas ℂ r₀
  have hr : r₀ ∈ φ.source := mem_chart_source ℂ r₀
  have hz : φ r₀ ∈ φ.target ∩ φ.symm ⁻¹' piece false :=
    ⟨φ.map_source hr, by rwa [mem_preimage, φ.left_inv hr]⟩
  have hD := φ.isOpen_inter_preimage_symm (isOpen_piece false)
  have h0 := deriv_fst_coords_ne_zero hφ hz.1 hz.2 (by rwa [φ.left_inv hr])
  have h1 : ContinuousAt (fun z => ‖deriv (fun z => (coords false (φ.symm z)).1) z‖) (φ r₀) :=
    (((differentiableOn_coords_symm hφ false).fst.deriv hD).continuousOn.continuousAt
      (hD.mem_nhds hz)).norm
  have h2 : ContinuousAt (fun r : Curve g => ‖(coords false r).2‖) r₀ :=
    ((continuousOn_coords false).continuousAt ((isOpen_piece false).mem_nhds h)).snd.norm
  set a := ‖deriv (fun z => (coords false (φ.symm z)).1) (φ r₀)‖
  have ha : 0 < a := norm_pos_iff.2 h0
  have hb : 0 < ‖(coords false r₀).2‖ + 1 := by positivity
  refine ⟨a / 2 / (‖(coords false r₀).2‖ + 1), by positivity, ?_⟩
  filter_upwards [(φ.continuousAt hr).eventually (h1.eventually_const_lt (half_lt_self ha)),
    h2.eventually_lt_const (lt_add_one _)] with r h3 h4
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  nlinarith [norm_nonneg (coords false r).2]

/-- The products of the roots are at most as big as the derivative of the coordinate in a chart. -/
private theorem exists_norm_coverForm_le (l : Fin 3) (r₀ : Curve 2) : ∃ C, 0 ≤ C ∧ ∀ᶠ r in 𝓝 r₀,
    r ∈ piece false → ∀ v, IsCurveLift r v →
      ‖v (l + 1).castSucc * v (l + 2).castSucc‖ * ‖coverForm l v‖ ≤ C * liftSize v *
        ‖deriv (fun z => (coords false ((chartAt ℂ r₀).symm z)).1) (chartAt ℂ r₀ r)‖ := by
  -- the product in homogeneous coordinates
  have key {r : Curve 2} (hr : r ∈ piece false) {v : Fin 4 → ℂ} (hv : IsCurveLift r v) :
      ∃ p q : ℂ, ‖p‖ ≤ liftSize v ∧ ‖q‖ ≤ liftSize v ∧ (coords false r).1 * q = p ∧
        v (l + 1).castSucc * v (l + 2).castSucc * coverForm l v = (coords false r).2 * q := by
    obtain ⟨p, q, hpq, hv, hr'⟩ := hv
    obtain ⟨hf, -, hc, -⟩ := coords_of_eq_enc hpq hr'
    have hq := hf.1 hr
    have h0 := hv 0
    have h1 := hv 1
    simp only [curveFactor, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h2 : p = (v 1 ^ 2 - v 0 ^ 2 / 7) / 2 := by rw [h0, h1]; ring
    have h3 : (5 * v 0 ^ 2 / 21 - v 1 ^ 2) / 2 = q := by rw [h0, h1]; ring
    have h4 {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * v 0 ^ 2 + b * v 1 ^ 2‖ ≤ liftSize v := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow, liftSize]
      nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖]
    refine ⟨p, q, ?_, ?_, ?_, ?_⟩
    · rw [h2, show (v 1 ^ 2 - v 0 ^ 2 / 7) / 2 = -(1 / 14) * v 0 ^ 2 + 1 / 2 * v 1 ^ 2 by ring]
      exact h4 (by norm_num) (by norm_num)
    · rw [← h3, show (5 * v 0 ^ 2 / 21 - v 1 ^ 2) / 2 = 5 / 42 * v 0 ^ 2 + -(1 / 2) * v 1 ^ 2 by
        ring]
      exact h4 (by norm_num) (by norm_num)
    · rw [hc hq, div_mul_cancel₀ _ hq]
    · rw [hc hq, coverForm, h3, Fin.prod_univ_four]
      fin_cases l <;> simp <;> field_simp
  by_cases h0 : r₀ ∈ piece false
  · obtain ⟨c, hc, h1⟩ := exists_mul_norm_snd_le h0
    refine ⟨c⁻¹, by positivity, ?_⟩
    filter_upwards [h1] with r h1 hr v hv
    obtain ⟨p, q, -, hq, -, h2⟩ := key hr hv
    rw [← norm_mul, h2, norm_mul, mul_comm, mul_comm c⁻¹, mul_assoc, ← div_eq_inv_mul]
    exact mul_le_mul hq ((le_div_iff₀' hc).2 h1) (norm_nonneg _) hv.liftSize_pos.le
  · obtain ⟨c, hc, h1⟩ := exists_sq_le_deriv_fst h0
    obtain ⟨ht, -⟩ := mem_piece_true_of_notMem h0
    have h2 : ContinuousAt (fun r : Curve 2 => ‖(coords true r).2‖) r₀ :=
      ((continuousOn_coords true).continuousAt ((isOpen_piece true).mem_nhds ht)).snd.norm
    refine ⟨(‖(coords true r₀).2‖ + 1) * c⁻¹, by positivity, ?_⟩
    filter_upwards [h1, h2.eventually_lt_const (lt_add_one _), (isOpen_piece true).mem_nhds ht]
      with r h1 h2 hrt hr v hv
    obtain ⟨p, q, hp, -, hpq, h3⟩ := key hr hv
    obtain ⟨ht0, h4⟩ := coords_of_ne (by decide) hrt hr
    have h5 : (coords false r).2 * q = (coords true r).2 * ((coords false r).1 ^ 2 * p) := by
      rw [← hpq, h4]
      field_simp
      ring
    rw [← norm_mul, h3, h5, norm_mul, norm_mul, norm_pow, mul_right_comm, mul_assoc (_ + 1),
      ← div_eq_inv_mul, mul_assoc]
    have h6 := (le_div_iff₀' hc).2 (h1 hr)
    gcongr

/-- **The size of the quotient** of the form `Re (F dx)` by a twisted holomorphic form near a point,
in terms of its values on a frame. -/
theorem IsStableFrame.exists_norm_mul_coverForm_le (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (l : Fin 3)
    (p₀ : curveRoots.Cover) : ∃ C, ∀ᶠ p in 𝓝 p₀, curveRoots.proj p ∈ ordinary 2 →
      ∀ v, IsCoverLift p v → ∀ (F : ℂ) (K : ℝ),
        (∀ m, |(F * frameDeriv (curveRoots.liftFrame u) m coverCoord p).re| ≤ K) →
          ‖v (l + 1).castSucc * v (l + 2).castSucc‖ * (‖F‖ * ‖coverForm l v‖) ≤
            C * K * liftSize v := by
  obtain ⟨C, -, h1⟩ := hn.exists_norm_mul_deriv_le (curveRoots.proj p₀)
  obtain ⟨D, hD, h2⟩ := exists_norm_coverForm_le l (curveRoots.proj p₀)
  refine ⟨D * C, ?_⟩
  filter_upwards [RootData.continuous_proj.continuousAt.eventually (h1.and h2)]
    with p ⟨h1, h2⟩ hp v hv F K hF
  have h3 := h1 hp.1 F K fun m => by
    rw [← frameDeriv_eq_of_mfderiv (RootData.contMDiff_proj (n := ∞) p |>.mdifferentiableAt
      (by simp)) (RootData.mfderiv_proj_liftFrame m p)]
    · exact hF m
    · exact (hasMFDerivAt_restrictScalars ((ContinuousLinearMap.fst ℂ ℂ ℂ).mdifferentiableAt.comp _
        ((mdifferentiableOn_coords false _ hp.1).mdifferentiableAt
          ((isOpen_piece false).mem_nhds hp.1)))).mdifferentiableAt
  have h4 := mul_le_mul_of_nonneg_left (h2 hp.1 v hv.1) (norm_nonneg F)
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hD hv.1.liftSize_pos.le)
  linarith

variable {hn : IsStableFrame 𝓘(ℝ, ℂ) n u} {a : Fin 2 → ℤˣ} {A : Fin 4 → ℂ × curveRoots.Cover → ℍ[ℝ]}
  {w : ℂ × curveRoots.Cover → FormSpace} (h : IsCoverField hn a A w)

include h in
/-- The form is bounded on the middle circles near a point of the covering. -/
private theorem IsCoverField.exists_norm_form_le (p₀ : curveRoots.Cover) :
    ∃ K, ∀ᶠ p in 𝓝 p₀, ∀ r : ℝ, ‖w (r * I, p)‖ ≤ K := by
  have h1 : Continuous fun q : curveRoots.Cover × ℝ => ‖w (q.2 * I, q.1)‖ :=
    (h.contMDiff_form.continuous.comp (by fun_prop)).norm
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun r : ℝ => w (r * I, p₀)) (h.contMDiff_form.continuous.comp (by fun_prop)).continuousOn
  refine ⟨K + 1, ?_⟩
  filter_upwards [(isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (P := fun p r => ‖w (r * I, p)‖ ≤ K + 1) fun r hr => (h1.continuousAt
      (x := (p₀, r))).eventually_le_const ((hK r hr).trans_lt (lt_add_one K))] with p hp r
  have h2 : Function.Periodic (fun r : ℝ => ‖w (r * I, p)‖) 1 := fun r => by
    have h3 : a • a • p = p := by
      rw [smul_smul, show a * a = 1 from funext fun i => Int.units_mul_self (a i), one_smul]
    have h4 := h.form_add_I (r * I) (a • p)
    rw [h3, h.form_smul] at h4
    simp only [Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul, h4]
    exact norm_twistForm_apply (norm_pairTwist a) _
  obtain ⟨r', hr', h3⟩ := h2.exists_mem_Ico₀ one_pos r
  exact h3.trans_le (hp r' (Ico_subset_Icc_self hr'))

include h in
/-- **The size of the quotient** of an element of the cokernel by a twisted holomorphic form on the
middle circles. -/
theorem IsCoverField.exists_norm_formRe_le (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
    (κ : ℂ) (l : Fin 3) (p₀ : curveRoots.Cover) :
    ∃ C, ∀ᶠ p in 𝓝 p₀, curveRoots.proj p ∈ ordinary 2 → ∀ v, IsCoverLift p v → ∀ r : ℝ,
      ‖v (l + 1).castSucc * v (l + 2).castSucc‖ *
        (‖formRe u κ l w (r * I, p)‖ + ‖formIm u κ l w (r * I, p)‖) ≤ C * liftSize v := by
  obtain ⟨C, h1⟩ := hn.exists_norm_mul_coverForm_le l p₀
  obtain ⟨K, hK⟩ := h.exists_norm_form_le p₀
  refine ⟨6 * ‖κ‖ * (C * K), ?_⟩
  filter_upwards [h1, hK] with p h1 hK hp v hv r
  set W := w (r * I, p)
  have h2 (j m : Fin 3) : |(coordCoeff u (fun k => W k.succ) p j *
      frameDeriv (curveRoots.liftFrame u) m coverCoord p).re| ≤ K := by
    have := RootData.isLocalHomeomorph_proj (a := curveRoots).isManifold_pullbackChartedSpace 𝓘(ℂ) ω
    rw [coordCoeff, ← eq_re_complexCoeff_mul (hn.liftFrame curveRoots) (s := 1)
      (fun p => by simpa using isQuarterTurn_liftFrame hu p) (mdifferentiableAt_coverCoord hp.1)
      (mfderiv_coverCoord_ne_zero hp) ?_ m]
    · have h3 := abs_real_inner_le_norm (partUnit j) (W m.succ)
      rw [norm_partUnit, one_mul] at h3
      exact h3.trans ((PiLp.norm_apply_le W m.succ).trans (hK r))
    · have h3 := congrArg (quaternionPart j) (h.isNormalFree.sum_smul (r * I, p))
      simpa only [map_sum, map_smul, map_zero, smul_eq_mul] using h3
  set V := ‖v (l + 1).castSucc * v (l + 2).castSucc‖
  have h3 (j : Fin 3) (f : ℂ → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖) :
      V * ‖f (κ * sheetForm l p * coordCoeff u (fun k => W k.succ) p j) • partUnit j‖ ≤
        ‖κ‖ * (C * K) * liftSize v := by
    rw [norm_smul, norm_partUnit, mul_one, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)).trans ?_
    have h4 := mul_le_mul_of_nonneg_left (h1 hp v hv _ K (h2 j)) (norm_nonneg κ)
    rw [norm_mul (_ * _), norm_mul κ, ← hv.coverForm_eq_sheetForm]
    linarith
  have h4 (f : ℂ → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖) :
      V * ‖∑ j, f (κ * sheetForm l p * coordCoeff u (fun k => W k.succ) p j) • partUnit j‖ ≤
        3 * (‖κ‖ * (C * K) * liftSize v) := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun j _ => h3 j f hf).trans (by simp)
  rw [formRe_eq_sum, formIm_eq_sum, mul_add]
  linarith [h4 _ Complex.abs_re_le_norm, h4 _ Complex.abs_im_le_norm]

end FurtherProofs.PropertyP
