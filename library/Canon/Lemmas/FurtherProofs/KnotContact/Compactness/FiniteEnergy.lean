/-
Curves of finite energy on the half plane and on the plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SmallEnergy
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Curves of finite energy

On the half plane a bounded curve whose energy is smaller than the actions of all cylinders is
constant, because its action tends to zero at infinity.  On the plane every bounded curve of finite
energy is constant.

## Main results

* `KnotContact.Compactness.IsSetting.exists_eq_of_energy_le`: the half plane.
* `KnotContact.Compactness.IsSetting.exists_eq_of_energy_ne_top`: the plane.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {S : Set ℂ}
  {T : Target} {u : ℂ → Phase}

/-- A curve without energy on balls has no energy at any point. -/
theorem IsFamily.density_eq_zero_of_energy (h : IsFamily 𝒯) (hT : T ∈ 𝒯)
    (hS : S = univ ∨ S = upperHalf) (hu : IsCurve T.acs L S univ u)
    (hE : ∀ r : ℕ, T.energy S (ball 0 r) u = 0) : ∀ z ∈ S, T.density S u z = 0 := fun z hz => by
  obtain ⟨h1, h2, h3⟩ : UniqueDiffOn ℝ S ∧ S ⊆ closure (interior S) ∧ MeasurableSet S := by
    rcases hS with rfl | rfl
    · simp [uniqueDiffOn_univ]
    · exact ⟨uniqueDiffOn_upperHalf, upperHalf_subset_closure,
        isClosed_upperHalf.measurableSet⟩
  refine h.density_eq_zero hT (T := fun _ => T) ⟨tendstoSmoothlyOn_const _ _ _,
    tendstoSmoothlyOn_const _ _ _⟩ hu h1 h2 h3 (tendstoSmoothlyOn_const _ _ u) (fun z _ => ?_) z
      ⟨mem_univ z, hz⟩
  obtain ⟨r, hr⟩ := exists_nat_gt (‖z‖ + 1)
  refine ⟨1, one_pos, tendsto_const_nhds.congr fun _ => (nonpos_iff_eq_zero.1 ?_).symm⟩
  rw [← hE r]
  exact lintegral_mono_set (inter_subset_inter_left _ (ball_subset_ball' (by
    rw [dist_zero_right]
    linarith)))

/-- **Curves on the half plane** whose energy is smaller than all actions are constant. -/
theorem IsSetting.exists_eq_of_energy_le (h : IsSetting 𝒯 L R V) {e C : ℝ} (he : 0 < e)
    (hC : HasGradientBound 𝒯 L R e C) {ℓ : ℝ} (hℓ : ∀ i, ℓ < |V.action i|) (hT : T ∈ 𝒯)
    (hu : IsBoundedCurve T L R upperHalf univ u)
    (hE : T.energy upperHalf univ u ≤ ENNReal.ofReal ℓ) : ∃ y, ∀ z ∈ upperHalf, u z = y := by
  have hA : ∀ r : ℝ, 0 < r → 0 ≤ T.halfAction u 0 r ∧
      T.energy upperHalf (ball 0 r) u = ENNReal.ofReal (T.halfAction u 0 r) := fun r hr => by
    simpa using h.isFamily.energy_eq h.isLagrangianCone hT hu.toIsCurve (κ := Empty) (x := 0)
      (p := fun i => i.elim) (s := fun i => i.elim) hr (fun i => i.elim) (fun i => i.elim)
        (fun i => i.elim) (subset_univ _)
  have hA' : ∀ r : ℝ, 0 < r → T.halfAction u 0 r ≤ max ℓ 0 := fun r hr => le_max_iff.2 (by
    rw [← ENNReal.ofReal_le_ofReal_iff', ← (hA r hr).2]
    exact (lintegral_mono_set (inter_subset_inter_left _ (subset_univ _))).trans hE)
  have h0 : Tendsto (T.halfAction u 0) atTop (𝓝 0) := by
    have hE' := (lintegral_mono_set (inter_subset_inter_left upperHalf
      (subset_univ (closedBall (0 : ℂ) 0)ᶜ))).trans hE
    refine (h.exists_end_infinity_of_bound he hC hT (r := 0) (hu.mono
      isClosed_closedBall.isOpen_compl (subset_univ _))
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE')).resolve_right ?_
    rintro ⟨i, hi, -⟩
    have h1 : 0 ≤ V.action i :=
      ge_of_tendsto hi ((eventually_gt_atTop 0).mono fun r hr => (hA r hr).1)
    have h2 := le_of_tendsto hi ((eventually_gt_atTop 0).mono hA')
    have h3 := hℓ i
    rw [abs_of_nonneg h1] at h3
    exact h.action_ne_zero i (h1.antisymm' ((le_max_iff.1 h2).resolve_left h3.not_ge))
  refine h.exists_eq T hT upperHalf (Or.inr rfl) u hu (h.isFamily.density_eq_zero_of_energy hT
    (Or.inr rfl) hu.toIsCurve fun r => nonpos_iff_eq_zero.1 (ge_of_tendsto
      (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal h0) ?_))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (r : ℝ)] with r' hr' hrr'
  rw [← (hA r' hr').2]
  exact lintegral_mono_set (inter_subset_inter_left _ (ball_subset_ball hrr'))

/-- The gradient bound for discs in the plane. -/
theorem HasGradientBound.gradientSize_le_plane {e C : ℝ} (hC : HasGradientBound 𝒯 L R e C)
    (h : IsFamily 𝒯) (hT : T ∈ 𝒯) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hu : IsBoundedCurve T L R univ (ball z r) u)
    (hE : T.energy univ (ball z r) u ≤ ENNReal.ofReal e) : gradientSize univ u z ≤ C / r := by
  let f : ℂ → ℂ := fun y => y + (z - r * Complex.I)
  have hf : ∀ y, f y ∈ ball z r ↔ y ∈ ball (r * Complex.I) r := fun y => by
    rw [mem_ball_iff_norm, mem_ball_iff_norm, show f y - z = y - r * Complex.I by ring]
  have hpos : ∀ y ∈ ball (r * Complex.I) r, 0 < y.im := fun y hy => by
    have h1 := (Complex.abs_im_le_norm (y - r * Complex.I)).trans_lt (mem_ball_iff_norm.1 hy)
    have h2 := (abs_lt.1 h1).1
    simp at h2
    linarith
  have hd : DifferentiableOn ℂ f (ball (r * Complex.I) r) := by fun_prop
  have hm : MapsTo f (ball (r * Complex.I) r ∩ upperHalf) (ball z r ∩ univ) := fun y hy =>
    ⟨(hf y).2 hy.1, mem_univ _⟩
  have hI : (r * Complex.I : ℂ) ∈ ball (r * Complex.I : ℂ) r ∩ upperHalf :=
    ⟨mem_ball_self hr, (hpos _ (mem_ball_self hr)).le⟩
  have h1 := hC T hT (u ∘ f) (r * Complex.I) r hI.2 hr
    (hu.comp (h.apply_apply T hT) uniqueDiffOn_upperHalf isOpen_ball hd hm
      fun y hy => by
        rw [frontier_upperHalf] at hy
        exact ((hpos y hy.1).ne' hy.2).elim)
    ((T.energy_comp hu.contDiffOn isOpen_ball uniqueDiffOn_upperHalf
      isClosed_upperHalf.measurableSet isOpen_ball hd (add_left_injective _).injOn (by
        refine (mapsTo_iff_image_subset.1 hm).antisymm fun y hy =>
          ⟨y - (z - r * Complex.I), ?_, sub_add_cancel _ _⟩
        have h1 := (hf (y - (z - r * Complex.I))).1 (by simpa [f] using hy.1)
        exact ⟨h1, (hpos _ h1).le⟩)).trans_le hE)
  rw [gradientSize_comp hu.contDiffOn isOpen_ball uniqueDiffOn_upperHalf isOpen_ball hd
    hm hI, deriv_add_const, deriv_id'', norm_one, one_mul] at h1
  simpa [f] using h1

theorem Target.form_scale {c : ℝ} (hc : c ≠ 0) (x y : Phase) :
    (T.scale c⁻¹).form (scaleFibre c x) (scaleFibre c y) = T.form x y := by
  simp only [Target.form, Target.scale, scaleFibre_inv_scaleFibre hc]
  simp only [scaleFibre, real_inner_smul_left]
  field_simp

private theorem exists_form_le (h : IsSetting 𝒯 L R V) {e C : ℝ} (he : 0 < e)
    (hC : HasGradientBound 𝒯 L R e C) (hT : T ∈ 𝒯) (hu : IsBoundedCurve T L R univ univ u)
    (hE : T.energy univ univ u ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) : ∃ᶠ n : ℕ in atTop,
      ∀ ζ ∈ sphere (0 : ℂ) 1, |T.form (u ((n + 1 : ℝ) * ζ)) (fderiv ℝ u ((n + 1 : ℝ) * ζ)
        ((n + 1 : ℝ) * (ζ * Complex.I)))| ≤ δ := by
  have ha : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hn0 : ∀ n : ℕ, ((n + 1 : ℝ) : ℂ) ≠ 0 := fun n => Complex.ofReal_ne_zero.2 (ha n).ne'
  -- the energy far out
  have hfar : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, T.energy univ {z | (m : ℝ) < ‖z‖} u ≤ ENNReal.ofReal ε :=
    fun ε hε => Target.exists_energy_le MeasurableSet.univ hE
      (fun m => isOpen_lt continuous_const continuous_norm)
      (fun m n hmn z hz => lt_of_le_of_lt (Nat.cast_le.2 hmn : (m : ℝ) ≤ n) hz) (subset_univ _)
      (eq_empty_of_forall_notMem fun z hz => by
        obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
        exact (mem_iInter.1 hz m).not_gt hm) hε
  -- the rescaled curves
  have hs : ∀ n : ℕ, 0 < ‖(u (n + 1 : ℝ)).2‖⁻¹ := fun n =>
    inv_pos.2 (norm_pos_iff.2 (hu.mapsTo ⟨mem_univ _, mem_univ _⟩))
  set s : ℕ → ℝ := fun n => ‖(u (n + 1 : ℝ)).2‖⁻¹
  set T' : ℕ → Target := fun n => T.scale (s n)⁻¹
  set v : ℕ → ℂ → Phase := fun n z => scaleFibre (s n) (u ((n + 1 : ℝ) * z))
  have hT' : ∀ n, T' n ∈ 𝒯 := fun n => h.isFamily.scale_mem T hT _ (inv_pos.2 (hs n))
  have hd : ∀ n : ℕ, DifferentiableOn ℂ (fun z : ℂ => ((n + 1 : ℝ) : ℂ) * z) univ := fun n => by
    fun_prop
  have hv : ∀ n, IsBoundedCurve (T' n) L R univ univ (v n) := fun n =>
    (hu.comp (h := fun z : ℂ => ((n + 1 : ℝ) : ℂ) * z) (h.isFamily.apply_apply T hT)
      uniqueDiffOn_univ isOpen_univ (hd n) (by simp) (by simp)).scale uniqueDiffOn_univ (hs n)
        fun x hx => h.isLagrangianCone.scale_mem x hx _ (hs n)
  have hEv : ∀ z : ℂ, z ≠ 0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (T' n).energy univ (ball z (‖z‖ / 2)) (v n) ≤ ENNReal.ofReal ε := fun z hz ε hε => by
    obtain ⟨m, hm⟩ := hfar ε hε
    have hz0 := half_pos (norm_pos_iff.2 hz)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (m / (‖z‖ / 2))]
      with n hn
    have ho : IsOpen {y : ℂ | m < ‖((n + 1 : ℝ) : ℂ) * y‖} :=
      isOpen_lt continuous_const (by fun_prop)
    refine (lintegral_mono_set (inter_subset_inter_left _ fun y hy => ?_)).trans
      (((T.energy_scale ((h.isFamily.contDiffOn_weight T hT).differentiableOn (by simp))
        uniqueDiffOn_univ MeasurableSet.univ (hs n) ho (u := u ∘ fun z => ((n + 1 : ℝ) : ℂ) * z)
          fun y _ => hu.mapsTo (by simp)).trans (T.energy_comp
            (hu.contDiffOn.mono (inter_subset_inter_left _ (subset_univ _)))
              (isOpen_lt continuous_const continuous_norm) uniqueDiffOn_univ MeasurableSet.univ ho
                ((hd n).mono (subset_univ _)) (mul_right_injective₀ (hn0 n)).injOn ?_)).trans_le hm)
    · have h1 := norm_sub_norm_le z y
      rw [← dist_eq_norm, dist_comm] at h1
      have h2 : ‖z‖ / 2 ≤ ‖y‖ := by linarith [mem_ball.1 hy]
      rw [mem_ofPred_eq, norm_mul, Complex.norm_of_nonneg (ha n).le]
      exact ((div_lt_iff₀ hz0).1 hn).trans_le (mul_le_mul (by linarith) h2 hz0.le (ha n).le)
    · rw [inter_univ, inter_univ]
      exact image_preimage_eq {y : ℂ | (m : ℝ) < ‖y‖} (mul_left_surjective₀ (hn0 n))
  obtain ⟨T₁, hT₁, w, φ, hφ, hw, hTT₁, hvw⟩ := h.isFamily.exists_subseq_isCurve h.isLagrangianCone
    (Or.inl rfl) (D := {0}ᶜ) isOpen_compl_singleton (by
      rw [inter_univ]
      exact (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected) hT' (u := v)
    (fun z hz => by
      have hz0 := norm_pos_iff.2 hz.1
      refine ⟨‖z‖ / 4, by positivity, C / (‖z‖ / 4), ?_⟩
      filter_upwards [hEv z hz.1 e he] with n hn
      refine ⟨((hv n).mono isOpen_ball (subset_univ _)).toIsCurve, fun y hy => ?_⟩
      exact hC.gradientSize_le_plane h.isFamily (hT' n) (by positivity)
        ((hv n).mono isOpen_ball (subset_univ _)) ((lintegral_mono_set (inter_subset_inter_left _
          (ball_subset_ball' (by linarith [mem_ball.1 hy.1])))).trans hn))
    (z₀ := 1) ⟨one_ne_zero, mem_univ _⟩
    (K := closedBall 0 R ×ˢ sphere 0 1) ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
    (fun x hx => ne_zero_of_mem_unit_sphere (⟨x.2, hx.2⟩ : sphere (0 : Space) 1))
    (.of_forall fun n => ⟨mem_closedBall_zero_iff.2 ((hv n).norm_le _ ⟨mem_univ _, mem_univ _⟩),
      mem_sphere_zero_iff_norm.2 (by
        show ‖s n • (u ((n + 1 : ℝ) * 1)).2‖ = 1
        rw [norm_smul, mul_one, Real.norm_of_nonneg (hs n).le,
          inv_mul_cancel₀ (inv_pos.1 (hs n)).ne'])⟩)
  have hb : IsBoundedCurve T₁ L R univ {0}ᶜ w := ⟨hw, fun z hz => le_of_tendsto
    ((hvw.tendsto_prod hw.contDiffOn hw.isOpen uniqueDiffOn_univ hz).1.comp
      (tendsto_const_prod hz)).fst_nhds.norm (.of_forall fun n =>
        (hv _).norm_le z ⟨mem_univ _, mem_univ _⟩)⟩
  have hd0 := h.isFamily.density_eq_zero hT₁ hTT₁ hw uniqueDiffOn_univ (by simp) MeasurableSet.univ
    hvw fun z hz => ⟨‖z‖ / 2, half_pos (norm_pos_iff.2 hz.1), ENNReal.tendsto_nhds_zero.2
      fun ε hε => by
        obtain ⟨ε', hε', hε''⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
        filter_upwards [hφ.tendsto_atTop.eventually (hEv z hz.1 ε'
          (ENNReal.ofReal_pos.1 hε''.1))] with n hn using hn.trans hε''.2.le⟩
  -- the limit is constant
  obtain ⟨y, hy⟩ : ∃ y, ∀ z ≠ 0, w z = y := by
    have hm : MapsTo Complex.exp (univ ∩ univ) ({0}ᶜ ∩ univ) := fun z _ =>
      ⟨Complex.exp_ne_zero z, mem_univ _⟩
    obtain ⟨y, hy⟩ := h.exists_eq T₁ hT₁ univ (Or.inl rfl) (w ∘ Complex.exp)
      (hb.comp (h.isFamily.apply_apply T₁ hT₁) uniqueDiffOn_univ isOpen_univ
        Complex.differentiable_exp.differentiableOn hm (by simp)) fun z hz => by
          rw [Target.density_comp hw.contDiffOn hw.isOpen uniqueDiffOn_univ isOpen_univ
            Complex.differentiable_exp.differentiableOn hm ⟨mem_univ z, hz⟩,
              hd0 _ (hm ⟨mem_univ z, hz⟩), mul_zero]
    exact ⟨y, fun z hz => by simpa [Complex.exp_log hz] using hy (Complex.log z) (mem_univ _)⟩
  -- the forms
  refine hφ.tendsto_atTop.frequently (Eventually.frequently ?_)
  have hform : ∀ (n : ℕ) (ζ : ℂ), T.form (u ((n + 1 : ℝ) * ζ)) (fderiv ℝ u ((n + 1 : ℝ) * ζ)
      ((n + 1 : ℝ) * (ζ * Complex.I))) =
        (T' n).form (v n ζ) (fderivWithin ℝ (v n) univ ζ (ζ * Complex.I)) := fun n ζ => by
    have h1 : fderivWithin ℝ (v n) univ ζ = (fibreScaling (s n)).comp
        (fderivWithin ℝ (u ∘ fun z => ((n + 1 : ℝ) : ℂ) * z) univ ζ) :=
      fderivWithin_scaleFibre (hs n) uniqueDiffWithinAt_univ
    have h2 := fderivWithin_comp_apply hu.contDiffOn isOpen_univ uniqueDiffOn_univ isOpen_univ
      (hd n) (by simp) ⟨mem_univ ζ, mem_univ ζ⟩ (ζ * Complex.I)
    rw [deriv_const_mul_field, deriv_id'', mul_one] at h2
    rw [h1, ContinuousLinearMap.comp_apply, h2, fderivWithin_univ, fibreScaling_apply]
    exact (Target.form_scale (hs n).ne' _ _).symm
  simp only [hform]
  refine eventually_forall_of_isCompact (isCompact_sphere _ _) fun ζ hζ => ?_
  have hsub : sphere (0 : ℂ) 1 ⊆ {0}ᶜ ∩ univ := fun z hz =>
    ⟨ne_zero_of_mem_unit_sphere ⟨z, hz⟩, mem_univ _⟩
  obtain ⟨h1, h2⟩ := hvw.tendsto_prod hw.contDiffOn hw.isOpen uniqueDiffOn_univ (hsub hζ)
  have hle : atTop ×ˢ 𝓝[sphere 0 1] ζ ≤ (atTop : Filter ℕ) ×ˢ 𝓝[{0}ᶜ ∩ univ] ζ :=
    Filter.prod_mono le_rfl (nhdsWithin_mono ζ hsub)
  replace h1 := h1.mono_left hle
  have h3 := (hTT₁.tendsto_weight (h.isFamily.contDiffOn_weight _ hT₁) (hw.mapsTo (hsub hζ))).1.comp
    (tendsto_fst.prodMk h1)
  have h4 : Tendsto (fun y : ℕ × ℂ => fderivWithin ℝ (v (φ y.1)) univ y.2 (y.2 * Complex.I))
      (atTop ×ˢ 𝓝[sphere 0 1] ζ) (𝓝 (fderivWithin ℝ w univ ζ (ζ * Complex.I))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto _).comp ((h2.mono_left hle).prodMk_nhds
      ((tendsto_snd.mono_right nhdsWithin_le_nhds).mul_const Complex.I))
  have h5 : fderivWithin ℝ w univ ζ = 0 := by
    have h5 : w =ᶠ[𝓝 ζ] fun _ => y := by
      filter_upwards [isOpen_ne.mem_nhds (hsub hζ).1] with z hz using hy z hz
    rw [fderivWithin_univ, h5.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
  have h6 := (h3.mul (h1.snd_nhds.inner h4.fst_nhds)).abs
  rw [h5, zero_apply, Prod.fst_zero, inner_zero_right, mul_zero, abs_zero] at h6
  exact h6.eventually_le_const hδ

/-- **Curves of finite energy on the plane** are constant. -/
theorem IsSetting.exists_eq_of_energy_ne_top (h : IsSetting 𝒯 L R V) {e C : ℝ} (he : 0 < e)
    (hC : HasGradientBound 𝒯 L R e C) (hT : T ∈ 𝒯) (hu : IsBoundedCurve T L R univ univ u)
    (hE : T.energy univ univ u ≠ ⊤) : ∃ y, ∀ z, u z = y := by
  have h0 : ∀ r : ℕ, T.energy univ (ball 0 r) u = 0 := fun r => by
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    have hδ : 0 < (ε : ℝ) / (2 * Real.pi) := div_pos hε (by positivity)
    obtain ⟨n, hn, hrn⟩ := ((exists_form_le h he hC hT hu hE hδ).and_eventually
      (eventually_ge_atTop r)).exists
    have hr : (r : ℝ) ≤ n + 1 := by exact_mod_cast hrn.trans n.le_succ
    refine (lintegral_mono_set (inter_subset_inter_left _ (ball_subset_ball hr))).trans
      ((h.isFamily.energy_eq_circle hT hu.toIsCurve (by positivity)).trans_le ?_)
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans
      ((intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * Real.pi))
        fun t _ => ?_).trans_eq ?_))
    · have h1 := hn (Complex.exp (t * Complex.I)) (by simp [Complex.norm_exp_ofReal_mul_I])
      rwa [← mul_assoc] at h1
    · rw [sub_zero, abs_of_pos (by positivity)]
      field_simp
  obtain ⟨y, hy⟩ := h.exists_eq T hT univ (Or.inl rfl) u hu
    (h.isFamily.density_eq_zero_of_energy hT (Or.inl rfl) hu.toIsCurve h0)
  exact ⟨y, fun z => hy z (mem_univ z)⟩

end KnotContact.Compactness
