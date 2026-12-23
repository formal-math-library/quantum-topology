/-
Functions are small behind high walls of a strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.HighWalls
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideBounds
import Canon.Lemmas.SeibergWitten.DiscSurface.WallLine

/-!
# Behind the barriers of high walls

The walls behind the edges of a wide strip have barriers. Behind them the functions on the strip are
as small as one likes, in comparison with the scale of the walls, except for the image of the
functions under the operator behind the beginning of the barriers.

On the lines along the strip the functions decay between the edge and the barrier. In the barrier
the mean of the real part of the square decays.

## Main result

* `FloerAnalysis.exists_integral_behind_le`
-/

open Complex MeasureTheory Set
open FurtherProofs.InstantonKnot (IsSlowWall wallField_apply)
open scoped BoundedContinuousFunction ComplexConjugate ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

/-- The value of a function at the end of the unit interval. -/
private theorem norm_sq_zero_le {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u) :
    ‖u 0‖ ^ 2 ≤ 2 * ∫ s in 0..1, (‖u s‖ ^ 2 + ‖deriv u s‖ ^ 2) := by
  have h0 := hu.continuous
  have h1 := hu.continuous_deriv le_rfl
  have h2 : ∫ s in (0 : ℝ)..1, (u s - (1 - s) • deriv u s) = u 0 := by
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun s : ℝ => -((1 - s) • u s)) (f' := fun s => u s - (1 - s) • deriv u s)
      (fun s _ => ?_) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    · rw [h3]
      simp
    · have h4 := (((hasDerivAt_id s).const_sub 1).smul
        (hu.differentiable one_ne_zero s).hasDerivAt).neg
      refine h4.congr_deriv ?_
      simp
      ring
  rw [← h2]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (intervalIntegral.norm_integral_le_integral_norm zero_le_one) 2).trans
      ((MeasurableRiemann.sq_intervalIntegral_le one_pos (by fun_prop)).trans ?_)
  rw [sub_zero, one_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs => ?_
  have h5 : ‖u s - (1 - s) • deriv u s‖ ≤ ‖u s‖ + ‖deriv u s‖ := by
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hs.1])
  exact (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans (add_sq_le ..)

/-- **Decay on a line**: in the barrier of a high wall the solutions of the equation are small. -/
private theorem exists_norm_sq_le {K : ℝ} (hK : 0 < K) : ∃ C > 0, ∀ {r α h x : ℝ} {B : Set ℝ}
    {m c : ℝ → ℝ} {u : ℝ → ℂ}, 0 < r → r * Real.exp h ^ 2 ≤ 1 → MeasurableSet B →
      volume B ≤ ENNReal.ofReal (K * r) → Continuous m → Continuous c →
      (∀ s ∈ Icc 0 1, m s = 0 ∧ c s = 0) →
      (∀ s ∈ Ioo α 0, s ∈ B → -(K / r) ≤ m s ∧ |c s| ≤ K / r) →
      (∀ s ∈ Ioo α 0, s ∉ B → r⁻¹ ≤ m s ∧ c s = 0) → ContDiff ℝ 1 u → (u α).im = 0 →
      x ∈ Icc α 0 → Real.log r⁻¹ - h ≤ ∫ s in x..0, m s →
        ‖u x‖ ^ 2 ≤ C * r * ∫ s in α..1,
          (‖u s‖ ^ 2 + ‖deriv u s - m s * conj (u s) + 2 * c s * (u s).im‖ ^ 2) := by
  set E := Real.exp (K * (1 + 2 * K)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine ⟨2 * (E * (2 + 8 * K ^ 3 * E)) + E + 4, by positivity, ?_⟩
  intro r α h x B m c u hr hrh hB hBr hm hc h01 hmB hmr hu hα hx hlog
  set g : ℝ → ℂ := fun s => deriv u s - m s * conj (u s) + 2 * c s * (u s).im with hg
  have hu0 := hu.continuous
  have hu1 := hu.continuous_deriv le_rfl
  have hgc : Continuous g := by fun_prop
  have hα0 : α ≤ 0 := hx.1.trans hx.2
  set T := ∫ s in α..1, (‖u s‖ ^ 2 + ‖g s‖ ^ 2)
  have hG (a b : ℝ) (ha : α ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : ∫ s in a..b, ‖g s‖ ^ 2 ≤ T := by
    refine (intervalIntegral.integral_mono_on hab
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s => ‖u s‖ ^ 2 + ‖g s‖ ^ 2).intervalIntegrable _ _)
      fun s _ => le_add_of_nonneg_left (sq_nonneg _)).trans ?_
    exact intervalIntegral.integral_mono_interval ha hab hb (.of_forall fun s => by positivity)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have hT : 0 ≤ T := intervalIntegral.integral_nonneg (by linarith) fun s _ => by positivity
  have hd (s : ℝ) : HasDerivAt u (deriv u s) s := (hu.differentiable one_ne_zero s).hasDerivAt
  have hy (s : ℝ) : deriv (fun s => (u s).im) s + m s * (u s).im = (g s).im := by
    have h1 : HasDerivAt (fun s => (u s).im) (deriv u s).im s :=
      imCLM.hasFDerivAt.comp_hasDerivAt s (hd s)
    rw [h1.deriv]
    simp [hg]
  have hre (s : ℝ) : HasDerivAt (fun s => (u s).re)
      (m s * (u s).re + ((g s).re - 2 * c s * (u s).im)) s := by
    refine (reCLM.hasFDerivAt.comp_hasDerivAt s (hd s) :
      HasDerivAt (fun s => (u s).re) (deriv u s).re s).congr_deriv ?_
    simp [hg]
  -- the imaginary part
  have h1 (s : ℝ) (hs : s ∈ Icc α 0) : (u s).im ^ 2 ≤ E * (r * T) := by
    have h2 := SeibergWitten.DiscSurface.sq_le_of_wall hK hr hs.1 hB hBr hm.continuousOn
      (fun x hx hxB => (hmB x ⟨hx.1, hx.2.trans_le hs.2⟩ hxB).1)
      (fun x hx hxB => (hmr x ⟨hx.1, hx.2.trans_le hs.2⟩ hxB).1) (imCLM.contDiff.comp hu)
    simp only [Function.comp_def, imCLM_apply, hα, hy, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add] at h2
    refine h2.trans ?_
    gcongr
    refine (intervalIntegral.integral_mono_on hs.1
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s => ‖g s‖ ^ 2).intervalIntegrable _ _) fun s _ => ?_).trans
        (hG α s le_rfl hs.1 (hs.2.trans zero_le_one))
    exact sq_le_sq.2 ((abs_im_le_norm _).trans (le_abs_self _))
  -- the real part
  set e : ℝ → ℝ := fun s => Real.exp (-∫ σ in s..0, m σ) with he
  have he' (s : ℝ) : HasDerivAt e (e s * m s) s := by
    have h2 := (intervalIntegral.integral_hasDerivAt_left (hm.intervalIntegrable s 0)
      hm.stronglyMeasurable.stronglyMeasurableAtFilter hm.continuousAt).neg.exp
    rwa [neg_neg] at h2
  set f : ℝ → ℝ := fun s => (u s).re - e s * (u 0).re with hf
  have hf' (s : ℝ) : HasDerivAt f (m s * f s + ((g s).re - 2 * c s * (u s).im)) s := by
    refine ((hre s).sub ((he' s).mul_const _)).congr_deriv ?_
    simp only [hf]
    ring
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s => (hf' s).continuousAt
  have hf1 : ContDiff ℝ 1 f := by
    refine contDiff_one_iff_deriv.2 ⟨fun s => (hf' s).differentiableAt, ?_⟩
    rw [show deriv f = _ from funext fun s => (hf' s).deriv]
    fun_prop
  have h2 : ∫ s in x..0, (deriv f s - m s * f s) ^ 2 ≤ (2 + 8 * K ^ 3 * E) * T := by
    set D := 8 * (K / r) ^ 2 * (E * (r * T)) with hD
    have hD0 : 0 ≤ D := by positivity
    have h3 := SeibergWitten.DiscSurface.integral_indicator_le hB hBr hK hr hD0
    have h4 : IntegrableOn (B.indicator fun _ => D) (Ioo x 0) := h3.1.mono_set fun s hs => hs.2
    have h5 : IntegrableOn (fun s => 2 * ‖g s‖ ^ 2) (Ioo x 0) :=
      (by fun_prop : Continuous fun s => 2 * ‖g s‖ ^ 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have h6 (s : ℝ) : deriv f s - m s * f s = (g s).re - 2 * c s * (u s).im := by
      rw [(hf' s).deriv, add_sub_cancel_left]
    simp only [h6]
    rw [intervalIntegral.integral_of_le hx.2, integral_Ioc_eq_integral_Ioo]
    refine (setIntegral_mono_on ((by fun_prop : Continuous _).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self) (h5.add h4) measurableSet_Ioo fun s hs => ?_).trans ?_
    · have h7 : (g s).re ^ 2 ≤ ‖g s‖ ^ 2 := sq_le_sq.2 ((abs_re_le_norm _).trans (le_abs_self _))
      have h8 : ((g s).re - 2 * c s * (u s).im) ^ 2 ≤
          2 * (g s).re ^ 2 + 8 * c s ^ 2 * (u s).im ^ 2 := by
        nlinarith [sq_nonneg ((g s).re + 2 * c s * (u s).im)]
      refine h8.trans (add_le_add (by linarith) ?_)
      have hs' : s ∈ Ioo α 0 := ⟨hx.1.trans_lt hs.1, hs.2⟩
      by_cases hsB : s ∈ B
      · rw [indicator_of_mem hsB, hD]
        have h9 : c s ^ 2 ≤ (K / r) ^ 2 := sq_le_sq.2 ((hmB s hs' hsB).2.trans (le_abs_self _))
        gcongr
        exact h1 s (Ioo_subset_Icc_self hs')
      · rw [indicator_of_notMem hsB, (hmr s hs' hsB).2]
        simp
    · rw [integral_add' h5 h4, integral_const_mul]
      have h7 := (setIntegral_mono_set h3.1 (.of_forall fun s => indicator_nonneg
        (fun _ _ => hD0) s) (LE.le.eventuallyLE fun s (hs : s ∈ Ioo x 0) => hs.2)).trans
          h3.2
      have h8 := hG x 0 hx.1 hx.2 zero_le_one
      rw [intervalIntegral.integral_of_le hx.2, integral_Ioc_eq_integral_Ioo] at h8
      have h9 : D * (K * r) = 8 * K ^ 3 * E * T := by
        rw [hD]
        field_simp
      linarith
  have h3 := SeibergWitten.DiscSurface.sq_le_of_wall' hK hr hx.2 hB hBr hm.continuousOn
    (fun s hs hsB => (hmB s ⟨hx.1.trans_lt hs.1, hs.2⟩ hsB).1)
    (fun s hs hsB => (hmr s ⟨hx.1.trans_lt hs.1, hs.2⟩ hsB).1) hf1
  have h4 : f 0 = 0 := by simp [hf, he]
  have h5 : e x ^ 2 ≤ r := by
    have h6 : e x ≤ r * Real.exp h := by
      rw [Real.log_inv] at hlog
      refine (Real.exp_le_exp.2 (show _ ≤ Real.log r + h by linarith)).trans_eq ?_
      rw [Real.exp_add, Real.exp_log hr]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le h6 2).trans ?_
    nlinarith
  have h6 : ‖u 0‖ ^ 2 ≤ 2 * T := by
    refine (norm_sq_zero_le hu).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    refine le_trans (le_of_eq (intervalIntegral.integral_congr fun s hs => ?_))
      (intervalIntegral.integral_mono_interval hα0 zero_le_one le_rfl
        (.of_forall fun s => by positivity)
        ((by fun_prop : Continuous fun s => ‖u s‖ ^ 2 + ‖g s‖ ^ 2).intervalIntegrable _ _))
    rw [uIcc_of_le zero_le_one] at hs
    simp [hg, h01 s hs]
  have h7 : ‖u x‖ ^ 2 = (f x + e x * (u 0).re) ^ 2 + (u x).im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, hf]
    ring
  have h8 : (u 0).re ^ 2 ≤ 2 * T :=
    (sq_le_sq.2 ((abs_re_le_norm _).trans (le_abs_self _))).trans h6
  have h9 : f x ^ 2 ≤ E * (2 + 8 * K ^ 3 * E) * (r * T) := by
    refine h3.trans ?_
    rw [h4, zero_pow two_ne_zero, zero_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hE0.le
    exact (mul_le_mul_of_nonneg_left h2 hr.le).trans_eq (by ring)
  have h10 : e x ^ 2 * (u 0).re ^ 2 ≤ r * (2 * T) := by gcongr
  rw [h7]
  nlinarith [h1 x hx, sq_nonneg (f x - e x * (u 0).re)]

/-- Integrals over strips. -/
private theorem integral_strip {F : ℂ → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F)
    {p q : ℝ} (hpq : p ≤ q) : IntervalIntegrable (fun s => ∫ t, F ⟨s, t⟩) volume p q ∧
      ∫ z in {z : ℂ | z.re ∈ Icc p q}, F z = ∫ s in p..q, ∫ t, F ⟨s, t⟩ ∧
      Integrable (fun t => ∫ s in p..q, F ⟨s, t⟩) ∧
      ∫ z in {z : ℂ | z.re ∈ Icc p q}, F z = ∫ t, ∫ s in p..q, F ⟨s, t⟩ := by
  have he := volume_preserving_equiv_real_prod.symm
  have h1 : (volume.restrict (Icc p q)).prod volume =
      (volume : Measure (ℝ × ℝ)).restrict
        (measurableEquivRealProd.symm ⁻¹' {z : ℂ | z.re ∈ Icc p q}) := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
    congr 1
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  have h2 : Integrable (fun p : ℝ × ℝ => F ⟨p.1, p.2⟩)
      ((volume.restrict (Icc p q)).prod volume) := by
    rw [h1]
    exact ((he.integrable_comp_emb measurableEquivRealProd.symm.measurableEmbedding).2
      (hF.integrable_of_hasCompactSupport hFc)).integrableOn
  rw [← he.setIntegral_preimage_emb measurableEquivRealProd.symm.measurableEmbedding, ← h1]
  simp only [intervalIntegral.integral_of_le hpq, ← integral_Icc_eq_integral_Ioc]
  refine ⟨?_, integral_prod _ h2, h2.integral_prod_right, integral_prod_symm _ h2⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hpq]
  exact h2.integral_prod_left

/-- The coefficients `m` and `c` of a wall on the left side of a strip, with a barrier of height `h`
from `q` to `q'`. -/
private structure IsSideWall (K r h α q q' : ℝ) (B : Set ℝ) (m c : ℝ × ℝ → ℝ) : Prop where
  le : α ≤ q' ∧ q' < q ∧ q ≤ 0
  continuous : Continuous m ∧ Continuous c
  measurableSet : MeasurableSet B
  volume_le : volume B ≤ ENNReal.ofReal (K * r)
  page {s : ℝ} (hs : s ∈ Icc 0 1) (t : ℝ) : m (s, t) = 0 ∧ c (s, t) = 0
  layer {s : ℝ} (hs : s ∈ Ioo α 0) (hB : s ∈ B) (t : ℝ) : -(K / r) ≤ m (s, t) ∧ |c (s, t)| ≤ K / r
  mass {s : ℝ} (hs : s ∈ Ico α 0) (hB : s ∉ B) (t : ℝ) : r⁻¹ ≤ m (s, t) ∧ c (s, t) = 0
  notMem {s : ℝ} (hs : s ∈ Ico α q) : s ∉ B
  static {s : ℝ} (hs : s ∈ Icc α q) (t : ℝ) : m (s, t) = m (s, 0)
  le_integral : h ≤ ∫ s in q'..q, m (s, 0)
  log_le_integral (t : ℝ) : Real.log r⁻¹ ≤ ∫ s in q'..0, m (s, t)

private theorem hasDerivAt_re {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w) (s t : ℝ) :
    HasDerivAt (fun s : ℝ => w ⟨s, t⟩) (fderiv ℝ w ⟨s, t⟩ 1) s := by
  have h1 : HasDerivAt (fun s : ℝ => (⟨s, t⟩ : ℂ)) 1 s := by
    simpa [← mk_eq_add_mul_I] using (hasDerivAt_id s).ofReal_comp.add_const (t * I)
  exact (hw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1

private theorem hasDerivAt_im {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w) (s t : ℝ) :
    HasDerivAt (fun t : ℝ => w ⟨s, t⟩) (fderiv ℝ w ⟨s, t⟩ I) t := by
  have h1 : HasDerivAt (fun t : ℝ => (⟨s, t⟩ : ℂ)) I t := by
    simpa [← mk_eq_add_mul_I] using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (s : ℂ)
  exact (hw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h1

/-- The derivative of the mean of the real part of the square. -/
private theorem hasDerivAt_integral_sq {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (s : ℝ) : HasDerivAt (fun s => ∫ t, (w ⟨s, t⟩ ^ 2).re)
      (∫ t, 2 * (w ⟨s, t⟩ * fderiv ℝ w ⟨s, t⟩ 1).re) s := by
  obtain ⟨R, hR⟩ := hwc.isCompact.isBounded.subset_closedBall 0
  have h1 (s t : ℝ) (h : (w ⟨s, t⟩ ^ 2).re ≠ 0) : ‖t‖ ≤ R := by
    have h2 : (⟨s, t⟩ : ℂ) ∈ tsupport w := subset_tsupport _ fun h' => h (by simp [h'])
    exact (abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 (hR h2))
  have h2 : ContDiff ℝ ∞ ↿fun s t : ℝ => (w ⟨s, t⟩ ^ 2).re :=
    reCLM.contDiff.comp ((hw.comp equivRealProdCLM.symm.contDiff).pow 2)
  have h3 := AngularForm.fderiv_integral_apply (μ := volume) isOpen_univ h2.contDiffOn
    (R := fun _ => R) continuousOn_const (fun s _ => h1 s) (mem_univ s) 1
  have h4 := (AngularForm.contDiffOn_integral (μ := volume) isOpen_univ h2.contDiffOn
    (R := fun _ => R) continuousOn_const fun s _ => h1 s).differentiableOn (by simp) s (mem_univ s)
  refine (h4.differentiableAt Filter.univ_mem).hasDerivAt.congr_deriv ?_
  rw [← fderiv_apply_one_eq_deriv, h3]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h5 : HasDerivAt (fun s => (w ⟨s, t⟩ ^ 2).re) _ s :=
    reCLM.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_re hw s t).fun_pow 2)
  beta_reduce
  rw [fderiv_apply_one_eq_deriv, h5.deriv]
  simp
  ring

private theorem integrable_slice {F : ℂ → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F)
    (s : ℝ) : Integrable fun t => F ⟨s, t⟩ := by
  refine (hF.comp (equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun t : ℝ => (s, t)))).integrable_of_hasCompactSupport
      (.intro (hFc.isCompact.image continuous_im) fun t ht => ?_)
  exact image_eq_zero_of_notMem_tsupport (f := F) fun h => ht ⟨(⟨s, t⟩ : ℂ), h, rfl⟩

/-- **Decay in the barrier**: the derivative of the mean of the real part of the square. -/
private theorem integral_sub_le {w : ℂ → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    {r m : ℝ} (hr : 0 < r) (hm : r⁻¹ ≤ m) (s : ℝ) :
    ∫ t, (m * ‖w ⟨s, t⟩‖ ^ 2 - r * ‖fderiv ℝ w ⟨s, t⟩ I -
      I * (fderiv ℝ w ⟨s, t⟩ 1 - m * conj (w ⟨s, t⟩))‖ ^ 2) ≤
        ∫ t, 2 * (w ⟨s, t⟩ * fderiv ℝ w ⟨s, t⟩ 1).re := by
  have h0 := hw.continuous
  have h1 (v : ℂ) : Continuous fun z => fderiv ℝ w z v :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : ∫ t, 2 * (w ⟨s, t⟩ * fderiv ℝ w ⟨s, t⟩ I).im = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => (w ⟨s, t⟩ ^ 2).im)
      (fun t => ?_) (integrable_slice (F := fun z => 2 * (w z * fderiv ℝ w z I).im) ?_ ?_ s)
      (integrable_slice (F := fun z => (w z ^ 2).im) ?_ ?_ s)
    · refine (imCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_im hw s t).fun_pow 2)).congr_deriv ?_
      simp
      ring
    · fun_prop
    · exact hwc.mono fun z hz h => hz (by simp [h])
    · fun_prop
    · exact hwc.mono fun z hz h => hz (by simp [h])
  have h3 : Integrable fun t => 2 * (w ⟨s, t⟩ * fderiv ℝ w ⟨s, t⟩ 1).re :=
    integrable_slice (F := fun z => 2 * (w z * fderiv ℝ w z 1).re) (by fun_prop)
      (hwc.mono fun z hz h => hz (by simp [h])) s
  have h4 : Integrable fun t => 2 * (w ⟨s, t⟩ * fderiv ℝ w ⟨s, t⟩ I).im :=
    integrable_slice (F := fun z => 2 * (w z * fderiv ℝ w z I).im) (by fun_prop)
      (hwc.mono fun z hz h => hz (by simp [h])) s
  rw [← sub_zero (∫ t, 2 * (w ⟨s, t⟩ * fderiv ℝ w ⟨s, t⟩ 1).re), ← h2, ← integral_sub h3 h4]
  refine integral_mono (integrable_slice (F := fun z => m * ‖w z‖ ^ 2 -
    r * ‖fderiv ℝ w z I - I * (fderiv ℝ w z 1 - m * conj (w z))‖ ^ 2) (by fun_prop)
      (hwc.mono' fun z hz => by_contra fun h => hz ?_) s) (h3.sub h4) fun t => ?_
  · simp [fderiv_of_notMem_tsupport ℝ h, image_eq_zero_of_notMem_tsupport h]
  · beta_reduce
    set a := w ⟨s, t⟩
    set f := fderiv ℝ w ⟨s, t⟩ I - I * (fderiv ℝ w ⟨s, t⟩ 1 - m * conj a) with hf
    have h5 : 2 * (a * fderiv ℝ w ⟨s, t⟩ 1).re - 2 * (a * fderiv ℝ w ⟨s, t⟩ I).im =
        2 * m * ‖a‖ ^ 2 - 2 * (a * f).im := by
      rw [← normSq_eq_norm_sq, normSq_apply, hf]
      simp
      ring
    have h6 : (a * f).im ≤ ‖a‖ * ‖f‖ := (im_le_norm _).trans_eq (norm_mul _ _)
    have h7 : 2 * (‖a‖ * ‖f‖) ≤ r⁻¹ * ‖a‖ ^ 2 + r * ‖f‖ ^ 2 := by
      have h8 := mul_nonneg (inv_pos.2 hr).le (sq_nonneg (‖a‖ - r * ‖f‖))
      have h9 : r⁻¹ * (‖a‖ - r * ‖f‖) ^ 2 =
          r⁻¹ * ‖a‖ ^ 2 - 2 * (‖a‖ * ‖f‖) + r * ‖f‖ ^ 2 := by
        field_simp
        ring
      linarith
    have h8 := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖a‖)
    rw [h5]
    linarith

/-- **Behind the barrier on the left side** of a strip functions are small. -/
private theorem exists_integral_side_le {K : ℝ} (hK : 0 < K) : ∃ C > 0, ∀ {r h α q q' : ℝ}
    {B : Set ℝ} {m c : ℝ × ℝ → ℝ} {w g : ℂ → ℂ}, 0 < r → 0 ≤ h → r * Real.exp h ^ 2 ≤ 1 →
      IsSideWall K r h α q q' B m c → ContDiff ℝ ∞ w → HasCompactSupport w →
      (∀ t, (w ⟨α, t⟩).im = 0) → (∀ z, g z = fderiv ℝ w z 1 - m (z.re, z.im) * conj (w z) +
        2 * c (z.re, z.im) * (w z).im) →
      ∫ z in {z : ℂ | z.re ∈ Icc α q'}, ‖w z‖ ^ 2 ≤ r ^ 2 *
        (C * Real.exp (-h) * (∫ z in {z : ℂ | z.re ∈ Icc α 1}, (‖w z‖ ^ 2 + ‖g z‖ ^ 2)) +
          ∫ z in {z : ℂ | z.re ∈ Icc α q}, ‖fderiv ℝ w z I - I * g z‖ ^ 2) := by
  obtain ⟨C, hC, hslice⟩ := exists_norm_sq_le hK
  refine ⟨C, hC, ?_⟩
  intro r h α q q' B m c w g hr hh hrh H hw hwc hα hg
  obtain ⟨hαq, hqq, hq0⟩ := H.le
  obtain ⟨hm, hc⟩ := H.continuous
  have hw0 := hw.continuous
  have hw1 (v : ℂ) : Continuous fun z => fderiv ℝ w z v :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgc : Continuous g := by
    rw [show g = _ from funext hg]
    fun_prop
  have h0 {z : ℂ} (hz : z ∉ tsupport w) : w z = 0 ∧ g z = 0 ∧ fderiv ℝ w z = 0 := by
    have h1 := image_eq_zero_of_notMem_tsupport hz
    have h2 := fderiv_of_notMem_tsupport ℝ hz
    exact ⟨h1, by simp [hg, h1, h2], h2⟩
  set μ : ℝ → ℝ := fun s => m (s, 0)
  have hμ : Continuous μ := by fun_prop
  have hμr (s : ℝ) (hs : s ∈ Ico α q) : r⁻¹ ≤ μ s :=
    (H.mass ⟨hs.1, hs.2.trans_le hq0⟩ (H.notMem hs) 0).1
  obtain ⟨x, hx, hxh⟩ := intermediate_value_Icc hqq.le (f := fun x => ∫ s in q'..x, μ s)
    (intervalIntegral.continuous_primitive (fun _ _ => hμ.intervalIntegrable _ _) q').continuousOn
    (show h ∈ Icc _ _ from ⟨by simpa using hh, H.le_integral⟩)
  -- the slices
  have hb : ∫ t, ‖w ⟨x, t⟩‖ ^ 2 ≤
      C * r * ∫ z in {z : ℂ | z.re ∈ Icc α 1}, (‖w z‖ ^ 2 + ‖g z‖ ^ 2) := by
    obtain ⟨-, -, h1, h2⟩ := integral_strip (F := fun z => ‖w z‖ ^ 2 + ‖g z‖ ^ 2) (by fun_prop)
      (hwc.mono' fun z hz => by_contra fun h => hz (by simp [h0 h]))
      (show α ≤ 1 by linarith)
    rw [h2, ← integral_const_mul]
    refine integral_mono (integrable_slice (F := fun z => ‖w z‖ ^ 2) (by fun_prop)
      (hwc.mono' fun z hz => by_contra fun h => hz (by simp [h0 h])) x) (h1.const_mul _)
      fun t => ?_
    have h3 (s : ℝ) : deriv (fun s => w ⟨s, t⟩) s = fderiv ℝ w ⟨s, t⟩ 1 :=
      (hasDerivAt_re hw s t).deriv
    have h4 := hslice (α := α) (m := fun s => m (s, t)) (c := fun s => c (s, t))
      (u := fun s => w ⟨s, t⟩) (x := x) hr hrh H.measurableSet H.volume_le (by fun_prop)
      (by fun_prop) (fun s hs => H.page hs t) (fun s hs hsB => H.layer hs hsB t)
      (fun s hs hsB => H.mass (Ioo_subset_Ico_self hs) hsB t) ?_ (hα t)
      ⟨hαq.trans hx.1, hx.2.trans hq0⟩ ?_
    · simpa only [h3, hg] using h4
    · exact (hw.of_le (by simp)).comp (equivRealProdCLM.symm.contDiff.comp
        (contDiff_id.prodMk contDiff_const))
    · have h5 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((by fun_prop : Continuous fun s => m (s, t)).intervalIntegrable q' x)
        ((by fun_prop : Continuous fun s => m (s, t)).intervalIntegrable x 0)
      have h6 : ∫ s in q'..x, m (s, t) = h := by
        rw [← hxh]
        refine intervalIntegral.integral_congr fun s hs => H.static ?_ t
        rw [uIcc_of_le hx.1] at hs
        exact ⟨hαq.trans hs.1, hs.2.trans hx.2⟩
      linarith [H.log_le_integral t]
  set f : ℂ → ℂ := fun z => fderiv ℝ w z I - I * g z with hf
  have hfc : Continuous f := by fun_prop
  set β : ℝ → ℝ := fun s => ∫ t, (w ⟨s, t⟩ ^ 2).re
  have hβ (s : ℝ) : HasDerivAt β _ s := hasDerivAt_integral_sq hw hwc s
  have hβc : Continuous β := continuous_iff_continuousAt.2 fun s => (hβ s).continuousAt
  have hi (F : ℝ → ℝ) (hF : Continuous F) {p q : ℝ} (hpq : p ≤ q) :=
    integral_strip (F := fun z => F z.re * ‖w z‖ ^ 2) (by fun_prop)
      (hwc.mono' fun z hz => by_contra fun h => hz (by simp [h0 h])) hpq
  have hj {p q : ℝ} (hpq : p ≤ q) := integral_strip (F := fun z => ‖f z‖ ^ 2) (by fun_prop)
      (hwc.mono' fun z hz => by_contra fun h => hz (by simp [hf, h0 h])) hpq
  -- the derivative of `β`
  have h1 (s : ℝ) (hs : s ∈ Ico α q) : (∫ t, μ s * ‖w ⟨s, t⟩‖ ^ 2) - r * ∫ t, ‖f ⟨s, t⟩‖ ^ 2 ≤
      ∫ t, 2 * (w ⟨s, t⟩ * fderiv ℝ w ⟨s, t⟩ 1).re := by
    refine le_of_eq_of_le ?_ (integral_sub_le hw hwc hr (hμr s hs) s)
    rw [← integral_const_mul, ← integral_sub]
    · refine integral_congr_ae (.of_forall fun t => ?_)
      have h2 := H.static (Ico_subset_Icc_self hs) t
      have h3 := (H.mass ⟨hs.1, hs.2.trans_le hq0⟩ (H.notMem hs) t).2
      simp [hf, hg, h2, h3, μ]
    · exact integrable_slice (F := fun z => μ s * ‖w z‖ ^ 2) (by fun_prop)
        (hwc.mono' fun z hz => by_contra fun h => hz (by simp [h0 h])) s
    · exact integrable_slice (F := fun z => r * ‖f z‖ ^ 2) (by fun_prop)
        (hwc.mono' fun z hz => by_contra fun h => hz (by simp [hf, h0 h])) s
  have h2 (s : ℝ) : β s ≤ ∫ t, ‖w ⟨s, t⟩‖ ^ 2 := by
    refine integral_mono (integrable_slice (F := fun z => (w z ^ 2).re) (by fun_prop)
      (hwc.mono' fun z hz => by_contra fun h => hz (by simp [h0 h])) s)
      (integrable_slice (F := fun z => ‖w z‖ ^ 2) (by fun_prop)
        (hwc.mono' fun z hz => by_contra fun h => hz (by simp [h0 h])) s) fun t => ?_
    exact (re_le_norm _).trans_eq (norm_pow _ _)
  have h3 : (∫ s in α..q', ∫ t, μ s * ‖w ⟨s, t⟩‖ ^ 2) - r * ∫ s in α..q', ∫ t, ‖f ⟨s, t⟩‖ ^ 2 ≤
      β q' := by
    have h4 : 0 ≤ β α := integral_nonneg fun t => by
      simp [pow_two, hα t, mul_self_nonneg]
    have h5 := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hαq hβc.continuousOn
      (fun s _ => (hβ s).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hαq).1
        ((hi μ hμ hαq).1.sub ((hj hαq).1.const_mul r)))
      fun s hs => h1 s ⟨hs.1.le, hs.2.trans hqq⟩
    rw [intervalIntegral.integral_sub (hi μ hμ hαq).1 ((hj hαq).1.const_mul r),
      intervalIntegral.integral_const_mul] at h5
    linarith
  set e : ℝ → ℝ := fun s => Real.exp (-∫ σ in q'..s, μ σ) with he
  have he' (s : ℝ) : HasDerivAt e (e s * -μ s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hμ.intervalIntegrable q' s)
      hμ.stronglyMeasurable.stronglyMeasurableAtFilter hμ.continuousAt).neg.exp
  have h4 : -(r * ∫ s in q'..x, ∫ t, ‖f ⟨s, t⟩‖ ^ 2) ≤ e x * β x - β q' := by
    have h5 := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hx.1
      (g := fun s => e s * β s) (continuous_iff_continuousAt.2 fun s =>
        ((he' s).mul (hβ s)).continuousAt).continuousOn
      (fun s _ => ((he' s).mul (hβ s)).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).1 ((hj hx.1).1.const_mul r).neg)
      fun s hs => ?_
    · simp only [Pi.neg_apply, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
        at h5
      rwa [show e q' = 1 by simp [he], one_mul] at h5
    · have hs' : s ∈ Ico α q := ⟨hαq.trans hs.1.le, hs.2.trans_le hx.2⟩
      have h6 : 0 ≤ μ s := (inv_pos.2 hr).le.trans (hμr s hs')
      have h7 : 0 ≤ r * ∫ t, ‖f ⟨s, t⟩‖ ^ 2 :=
        mul_nonneg hr.le (integral_nonneg fun _ => sq_nonneg _)
      have h8 := h1 s hs'
      rw [integral_const_mul] at h8
      have h9 : e s ≤ 1 := by
        refine Real.exp_le_one_iff.2 (neg_nonpos.2 (intervalIntegral.integral_nonneg hs.1.le
          fun σ hσ => (inv_pos.2 hr).le.trans (hμr σ ⟨hαq.trans hσ.1, ?_⟩)))
        exact hσ.2.trans_lt hs'.2
      have h10 := mul_le_mul_of_nonneg_left (h2 s) h6
      have h11 := mul_le_mul_of_nonneg_left h8 (Real.exp_pos (-∫ σ in q'..s, μ σ)).le
      have h12 := mul_le_mul_of_nonneg_left h10 (Real.exp_pos (-∫ σ in q'..s, μ σ)).le
      have h13 := mul_le_mul_of_nonneg_right h9 h7
      simp only [Pi.neg_apply]
      linarith
  have h5 : ∫ z in {z : ℂ | z.re ∈ Icc α q'}, ‖w z‖ ^ 2 ≤
      r * ∫ s in α..q', ∫ t, μ s * ‖w ⟨s, t⟩‖ ^ 2 := by
    have h6 := hi (fun _ => 1) continuous_const hαq
    simp only [one_mul] at h6
    rw [h6.2.1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hαq h6.1 ((hi μ hμ hαq).1.const_mul r) fun s hs => ?_
    rw [integral_const_mul, ← mul_assoc]
    refine le_mul_of_one_le_left (integral_nonneg fun _ => sq_nonneg _) ?_
    have := mul_le_mul_of_nonneg_left (hμr s ⟨hs.1, hs.2.trans_lt hqq⟩) hr.le
    rwa [mul_inv_cancel₀ hr.ne'] at this
  have h6 : (∫ s in α..q', ∫ t, ‖f ⟨s, t⟩‖ ^ 2) + ∫ s in q'..x, ∫ t, ‖f ⟨s, t⟩‖ ^ 2 ≤
      ∫ z in {z : ℂ | z.re ∈ Icc α q}, ‖f z‖ ^ 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hj hαq).1 (hj hx.1).1,
      (hj (hαq.trans hqq.le)).2.1]
    exact intervalIntegral.integral_mono_interval le_rfl (hαq.trans hx.1) hx.2
      (.of_forall fun s => integral_nonneg fun _ => sq_nonneg _) (hj (hαq.trans hqq.le)).1
  have h7 : e x = Real.exp (-h) := congrArg (fun y => Real.exp (-y)) hxh
  have h8 := mul_le_mul_of_nonneg_left ((h2 x).trans hb) (Real.exp_pos (-h)).le
  rw [h7] at h4
  refine h5.trans ?_
  rw [pow_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  have h9 := mul_le_mul_of_nonneg_left h6 hr.le
  linarith

/-- The integral over both sides of a strip. -/
private theorem setIntegral_sides {F : ℂ → ℝ} (hF : Integrable F) {α β x y : ℝ} (hx : α ≤ x)
    (hxy : x < y) (hy : y ≤ β) : ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo x y}, F z =
      (∫ z in {z : ℂ | z.re ∈ Icc α x}, F z) + ∫ z in {z : ℂ | z.re ∈ Icc y β}, F z := by
  refine Eq.trans ?_ (setIntegral_union (disjoint_left.2 fun z h h' =>
    (h.2.trans_lt hxy).not_ge h'.1) (measurableSet_Icc.preimage measurable_re) hF.integrableOn
      hF.integrableOn)
  congr 2
  ext z
  constructor
  · rintro ⟨h, h'⟩
    rcases le_or_gt z.re x with h1 | h1
    · exact .inl ⟨h.1, h1⟩
    · exact .inr ⟨not_lt.1 fun h2 => h' ⟨h1, h2⟩, h.2⟩
  · rintro (h | h)
    · exact ⟨⟨h.1, h.2.trans (hxy.le.trans hy)⟩, fun h' => h'.1.not_ge h.2⟩
    · exact ⟨⟨hx.trans (hxy.le.trans h.1), h.2⟩, fun h' => h'.2.not_ge h.1⟩

/-- **Behind the barriers on both sides** of a strip functions are small. -/
private theorem exists_integral_sides_le {K : ℝ} (hK : 0 < K) : ∃ C > 0, ∀ {r h α β : ℝ}
    {B : Set ℝ} {m c : ℝ × ℝ → ℝ} {q q' : Bool → ℝ} {w g : ℂ → ℂ}, 0 < r → 0 ≤ h →
      r * Real.exp h ^ 2 ≤ 1 → IsSideWall K r h α (q false) (q' false) B m c →
      IsSideWall K r h (1 - β) (1 - q true) (1 - q' true) ((1 - ·) ⁻¹' B)
        (fun p => -m (1 - p.1, p.2)) (fun p => c (1 - p.1, p.2)) → ContDiff ℝ ∞ w →
      HasCompactSupport w → (∀ t, (w ⟨α, t⟩).im = 0) → (∀ t, (w ⟨β, t⟩).im = 0) →
      (∀ z, g z = fderiv ℝ w z 1 - m (z.re, z.im) * conj (w z) +
        2 * c (z.re, z.im) * (w z).im) →
      ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q' false) (q' true)}, ‖w z‖ ^ 2 ≤ r ^ 2 *
        (C * Real.exp (-h) * (∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖w z‖ ^ 2 + ‖g z‖ ^ 2)) +
          ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q false) (q true)},
            ‖fderiv ℝ w z I - I * g z‖ ^ 2) := by
  obtain ⟨C, hC, hside⟩ := exists_integral_side_le hK
  refine ⟨2 * C, by positivity, ?_⟩
  intro r h α β B m c q q' w g hr hh hrh H H' hw hwc hα hβ hg
  let e : ℂ ≃ₜ ℂ := conjLIE.toHomeomorph.trans (Homeomorph.subLeft 1)
  have he (z : ℂ) : e z = 1 - conj z := rfl
  have hep : MeasurePreserving e := (Measure.measurePreserving_sub_left volume 1).comp
    conjLIE.measurePreserving
  have hfd (z v : ℂ) : fderiv ℝ (fun z => conj (w (e z))) z v =
      conj (fderiv ℝ w (e z) (-conj v)) := by
    have h1 : HasFDerivAt e (-(conjCLE : ℂ →L[ℝ] ℂ)) z := conjCLE.hasFDerivAt.const_sub 1
    have h2 : HasFDerivAt (fun z => conj (w (e z))) _ z := conjCLE.hasFDerivAt.comp z
      ((hw.differentiable (by simp) (e z)).hasFDerivAt.comp z h1)
    rw [h2.fderiv]
    rfl
  have h1 := hside hr hh hrh H hw hwc hα hg
  have h2 := hside (w := fun z => conj (w (e z))) (g := fun z => -conj (g (e z))) hr hh hrh H'
    (conjCLE.contDiff.comp (hw.comp (contDiff_const.sub conjCLE.contDiff)))
    ((hwc.comp_homeomorph e).comp_left (map_zero _)) (fun t => ?_) fun z => ?_
  · have hI (F : ℂ → ℝ) (x : ℝ) : ∫ z in {z : ℂ | z.re ∈ Icc (1 - β) (1 - x)}, F (e z) =
        ∫ z in {z : ℂ | z.re ∈ Icc x β}, F z := by
      refine Eq.trans ?_ (hep.setIntegral_preimage_emb e.measurableEmbedding F _)
      congr 2
      ext z
      have h3 : (e z).re = 1 - z.re := by simp [he]
      constructor
      · exact fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
      · exact fun h => ⟨by linarith [h.2], by linarith [h.1]⟩
    have hn (z : ℂ) : ‖fderiv ℝ (fun z => conj (w (e z))) z I - I * -conj (g (e z))‖ =
        ‖fderiv ℝ w (e z) I - I * g (e z)‖ := by
      rw [← RCLike.norm_conj (fderiv ℝ w (e z) I - I * g (e z)), hfd]
      simp
    have h3 := hI (fun z => ‖w z‖ ^ 2 + ‖g z‖ ^ 2) 0
    rw [sub_zero] at h3
    simp only [hn, RCLike.norm_conj, norm_neg] at h2
    rw [h3, hI (fun z => ‖w z‖ ^ 2), hI fun z => ‖fderiv ℝ w z I - I * g z‖ ^ 2] at h2
    obtain ⟨hα1, hα2, hα3⟩ := H.le
    obtain ⟨hβ1, hβ2, hβ3⟩ := H'.le
    obtain ⟨hm, hc⟩ := H.continuous
    have hw0 := hw.continuous
    have hw1 (v : ℂ) : Continuous fun z => fderiv ℝ w z v :=
      (hw.continuous_fderiv (by simp)).clm_apply continuous_const
    have hgc : Continuous g := by
      rw [show g = _ from funext hg]
      fun_prop
    have hi {F : ℂ → ℝ} (hF : Continuous F) (h : ∀ z, w z = 0 → fderiv ℝ w z = 0 → F z = 0) :
        Integrable F := hF.integrable_of_hasCompactSupport (hwc.mono' fun z hz =>
      by_contra fun hz' => hz (h z (image_eq_zero_of_notMem_tsupport hz')
        (fderiv_of_notMem_tsupport ℝ hz')))
    have h4 : Integrable fun z => ‖w z‖ ^ 2 + ‖g z‖ ^ 2 :=
      hi (by fun_prop) fun z h h' => by simp [hg, h, h']
    have h5 {x y : ℝ} (hx : α ≤ x) (hy : y ≤ β) :
        ∫ z in {z : ℂ | z.re ∈ Icc x y}, (‖w z‖ ^ 2 + ‖g z‖ ^ 2) ≤
          ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖w z‖ ^ 2 + ‖g z‖ ^ 2) :=
      setIntegral_mono_set h4.integrableOn (.of_forall fun z => by positivity)
        (LE.le.eventuallyLE fun z hz => ⟨hx.trans hz.1, hz.2.trans hy⟩)
    rw [setIntegral_sides (hi (by fun_prop) fun z h _ => by simp [h]) hα1 (by linarith)
      (by linarith), setIntegral_sides (hi (by fun_prop) fun z h h' => by simp [hg, h, h'])
        (hα1.trans hα2.le) (by linarith) (by linarith)]
    refine (add_le_add h1 h2).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
    have h6 : 0 ≤ C * Real.exp (-h) := by positivity
    have h7 := mul_le_mul_of_nonneg_left (h5 le_rfl (show 1 ≤ β by linarith)) h6
    have h8 := mul_le_mul_of_nonneg_left (h5 (show α ≤ 0 by linarith) le_rfl) h6
    linarith
  · have h3 : e ⟨1 - β, t⟩ = ⟨β, t⟩ := by
      rw [he]
      apply Complex.ext <;> simp
    rw [conj_im, h3, hβ, neg_zero]
  · have h3 : (e z).re = 1 - z.re ∧ (e z).im = z.im := by simp [he]
    rw [hg, hfd, h3.1, h3.2]
    simp [map_ofNat]
    ring

variable {d : ℕ} {K κ r h α β : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
  {p q q' : Fin d → Bool → ℝ}

/-- The left side of a strip with high walls. -/
private theorem isSideWall_left (hh : 0 < h) {j : Fin d}
    (H : IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j))
    (H' : IsHighWall r α β (B j) (m j) (q j) (q' j)) (hb : HasBarriers r α β h m c p q q')
    (hr : 0 < r) : IsSideWall K r h α (q j false) (q' j false) (B j) (m j) (c j) := by
  obtain ⟨h1, h2, h3, h4⟩ := hb.left j
  obtain ⟨h5, h6, h7, h8⟩ := hb.right j
  obtain ⟨w, hw, -, hw1, hw2⟩ := hb.exists_left j
  have hβ {s : ℝ} (hs : s ≤ 0) : s ≤ β := by linarith
  refine ⟨⟨by linarith, h2.lt_of_ne fun h9 => ?_, by linarith⟩, ⟨by fun_prop, by fun_prop⟩,
    (H.isThinWall 0).measurableSet, (H.isThinWall 0).volume_le,
    fun hs t => (H.isThinWall t).page hs, fun {s} hs hB t => ?_, fun {s} hs hB t => ?_,
    fun hs hB => (H'.subset hB).1.not_gt hs.2, fun {s} hs t => ?_, ?_, H'.log_left⟩
  · rw [h9, intervalIntegral.integral_same] at hw1
    exact hw1.not_gt hh
  · have h9 := (H.isThinWall t).left (Ioo_subset_Icc_self hs)
    have h10 := (H.isThinWall t).shear ⟨hs.1.le, hβ hs.2.le⟩
    rw [indicator_of_mem hB] at h9 h10
    exact ⟨h9, h10⟩
  · have h10 := (H.isThinWall t).shear ⟨hs.1, hβ hs.2.le⟩
    rw [indicator_of_notMem hB] at h10
    exact ⟨H'.left hs hB t, abs_nonpos_iff.1 h10⟩
  · exact H'.static ⟨hs.1, hβ (by linarith [hs.2])⟩ (fun h => h.1.not_ge hs.2) t
  · refine hw1.trans (intervalIntegral.integral_mono_on h2 (hw.intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs => ?_)
    exact (hw2 s ⟨by linarith [hs.1], hs.2⟩ 0).1

/-- The right side of a strip with high walls. -/
private theorem isSideWall_right (hh : 0 < h) {j : Fin d}
    (H : IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j))
    (H' : IsHighWall r α β (B j) (m j) (q j) (q' j)) (hb : HasBarriers r α β h m c p q q')
    (hr : 0 < r) : IsSideWall K r h (1 - β) (1 - q j true) (1 - q' j true) ((1 - ·) ⁻¹' B j)
      (fun p => -m j (1 - p.1, p.2)) fun p => c j (1 - p.1, p.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := hb.left j
  obtain ⟨h5, h6, h7, h8⟩ := hb.right j
  obtain ⟨w, hw, -, hw1, hw2⟩ := hb.exists_right j
  have hα {s : ℝ} (hs : 1 ≤ s) : α ≤ s := by linarith
  refine ⟨⟨by linarith, (sub_lt_sub_iff_left 1).2 (h7.lt_of_ne fun h9 => ?_), by linarith⟩,
    ⟨by fun_prop, by fun_prop⟩, (H.isThinWall 0).measurableSet.preimage (by fun_prop),
    ((Measure.measurePreserving_sub_left volume 1).measure_preimage
      (H.isThinWall 0).measurableSet.nullMeasurableSet).trans_le (H.isThinWall 0).volume_le,
    fun {s} hs t => ?_, fun {s} hs hB t => ?_, fun {s} hs hB t => ?_,
    fun {s} hs hB => (H'.subset hB).2.not_gt (by linarith [hs.2]), fun {s} hs t => ?_, ?_,
    fun t => ?_⟩
  · rw [h9, intervalIntegral.integral_same] at hw1
    exact hw1.not_gt hh
  · have h9 := (H.isThinWall t).page (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact ⟨neg_eq_zero.2 h9.1, h9.2⟩
  · change 1 - s ∈ B j at hB
    have h9 := (H.isThinWall t).right (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h10 := (H.isThinWall t).shear (s := 1 - s) ⟨hα (by linarith [hs.2]), by linarith [hs.1]⟩
    rw [indicator_of_mem hB] at h9 h10
    exact ⟨neg_le_neg h9, h10⟩
  · change 1 - s ∉ B j at hB
    have h10 := (H.isThinWall t).shear (s := 1 - s) ⟨hα (by linarith [hs.2]), by linarith [hs.1]⟩
    rw [indicator_of_notMem hB] at h10
    exact ⟨H'.right ⟨by linarith [hs.2], by linarith [hs.1]⟩ hB t, abs_nonpos_iff.1 h10⟩
  · exact congrArg Neg.neg (H'.static ⟨hα (by linarith [hs.2]), by linarith [hs.1]⟩
      (fun h => h.2.not_ge (by linarith [hs.2])) t)
  · rw [intervalIntegral.integral_comp_sub_left fun s => -m j (s, 0)]
    simp only [sub_sub_cancel]
    refine hw1.trans (intervalIntegral.integral_mono_on h7 (hw.intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun s hs => ?_)
    exact (hw2 s ⟨hs.1, by linarith [hs.2]⟩ 0).1
  · rw [intervalIntegral.integral_comp_sub_left fun s => -m j (s, t)]
    simp only [sub_sub_cancel, sub_zero, intervalIntegral.integral_neg]
    exact H'.log_right t

/-- **Behind the barriers of high walls** functions on a wide strip are small, in comparison with
the scale `r` of the walls. -/
theorem exists_integral_behind_le (d : ℕ) {K κ A : ℝ} (hK : 0 < K) (hκ : 0 < κ) : ∃ L₀ > 0,
    ∀ ε > 0, ∃ h₀ r₀ : ℝ, 0 < r₀ ∧ ∀ {r α β : ℝ} {B : Fin d → Set ℝ}
      {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
      {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
      {p q q' : Fin d → Bool → ℝ} {a : ℂ → EuclideanSpace ℂ (Fin d)}, 0 < r → r ≤ r₀ →
      α ∈ Icc (-L₀) 0 → β ∈ Icc 1 (1 + L₀) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) →
      (∀ j, IsHighWall r α β (B j) (m j) (q j) (q' j)) → ‖S‖ ≤ A →
      HasBarriers r α β h₀ m c p q q' → IsStripTest α β a → ∀ j,
        ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q' j false) (q' j true)}, ‖a z j‖ ^ 2 ≤
          r ^ 2 * ((ε * ∫ z in {z : ℂ | z.re ∈ Icc α β},
              (‖wideOperator S m c a z‖ ^ 2 + ‖a z‖ ^ 2)) +
            4 * ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
              ‖wideOperator S m c a z j‖ ^ 2) := by
  obtain ⟨C, hC, hside⟩ := exists_integral_sides_le hK
  obtain ⟨C₀, hC₀, htime⟩ := exists_integral_timeDeriv_le d hK hκ (abs_nonneg A)
  obtain ⟨L₀, hL₀, htime⟩ := htime 1 one_pos
  refine ⟨L₀, hL₀, fun ε hε => ?_⟩
  set M := C * (10 + 6 * C₀ ^ 2 + 3 * A ^ 2) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨M / ε, Real.exp (-(M / ε)) ^ 2, by positivity, ?_⟩
  set h := M / ε with hh
  have hh0 : 0 < h := by positivity
  have hMh : M * Real.exp (-h) ≤ ε := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos h)]
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp h) hε.le
    rw [mul_add, hh, mul_div_cancel₀ _ hε.ne'] at h1
    linarith
  intro r α β B m m' c c' S p q q' a hr hr₀ hα hβ hw hw' hS hb ha j
  have hr1 : r * Real.exp h ^ 2 ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hr₀ (sq_nonneg (Real.exp h))
    rwa [← mul_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow] at h1
  have ht := (htime hr le_rfl hα hβ hw (hS.trans (le_abs_self A)) ha).1
  have hfd (z v : ℂ) : fderiv ℝ (fun z => a z j) z v = fderiv ℝ a z v j := by
    have h1 : HasFDerivAt (fun z => a z j) _ z := ((EuclideanSpace.proj j :
      EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp z
        (ha.contDiff.differentiable (by simp) z).hasFDerivAt
    rw [h1.fderiv]
    rfl
  set g : ℂ → ℂ := fun z => fderiv ℝ (fun z => a z j) z 1 - m j (z.re, z.im) * conj (a z j) +
    2 * c j (z.re, z.im) * (a z j).im with hg
  set T : ℂ → EuclideanSpace ℂ (Fin d) := fun z =>
    {z : ℂ | z.re ∈ Icc 0 1}.indicator (fun z => S (z.re, z.im)) z (a z) with hT
  have hD (z : ℂ) : wideOperator S m c a z j =
      fderiv ℝ (fun z => a z j) z I - I * g z + T z j := by
    simp only [wideOperator, wideField, hg, hfd, hT, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, add_apply, wallField_apply, wallMap_apply, smul_eq_mul]
    ring
  have hTz (z : ℂ) : ‖T z‖ ≤ |A| * ‖a z‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ ((norm_indicator_le_norm_self _ z).trans
      ((S.norm_coe_le_norm _).trans (hS.trans (le_abs_self A)))) _
  have h1 (z : ℂ) : ‖a z j‖ ^ 2 + ‖g z‖ ^ 2 ≤ (1 + 3 * A ^ 2) * ‖a z‖ ^ 2 +
      3 * ‖fderiv ℝ a z I‖ ^ 2 + 3 * ‖wideOperator S m c a z‖ ^ 2 := by
    have h2 : ‖g z‖ ≤ ‖fderiv ℝ a z I‖ + |A| * ‖a z‖ + ‖wideOperator S m c a z‖ := by
      have h3 : I * g z = fderiv ℝ a z I j + T z j - wideOperator S m c a z j := by
        rw [hD, hfd]
        ring
      rw [← one_mul ‖g z‖, ← norm_I, ← norm_mul, h3]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (PiLp.norm_apply_le _ j) ((PiLp.norm_apply_le _ j).trans (hTz z))))
          (PiLp.norm_apply_le _ j))
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (a z) j) 2
    have h5 : (|A| * ‖a z‖) ^ 2 = A ^ 2 * ‖a z‖ ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (‖fderiv ℝ a z I‖ - |A| * ‖a z‖),
      sq_nonneg (‖fderiv ℝ a z I‖ - ‖wideOperator S m c a z‖),
      sq_nonneg (|A| * ‖a z‖ - ‖wideOperator S m c a z‖)]
  have hi1 : Integrable fun z => ‖a z‖ ^ 2 :=
    (ha.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (ha.hasCompactSupport.mono fun z hz h => hz (by simp [h]))
  have hi2 : Integrable fun z => ‖fderiv ℝ a z I‖ ^ 2 :=
    (((ha.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const).norm.pow 2).integrable_of_hasCompactSupport
        ((ha.hasCompactSupport.fderiv ℝ).mono fun z hz h => hz (by simp [h]))
  have hi3 := integrable_norm_wideOperator_sq S m c ha.contDiff ha.hasCompactSupport
  have h2 : ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖a z j‖ ^ 2 + ‖g z‖ ^ 2) ≤
      (10 + 6 * C₀ ^ 2 + 3 * A ^ 2) * ∫ z in {z : ℂ | z.re ∈ Icc α β},
        (‖wideOperator S m c a z‖ ^ 2 + ‖a z‖ ^ 2) := by
    have h3 := (hi1.const_mul (1 + 3 * A ^ 2)).fun_add (hi2.const_mul 3)
    refine (integral_mono_of_nonneg (.of_forall fun z => by positivity)
      (h3.fun_add (hi3.const_mul 3)).integrableOn (.of_forall h1)).trans ?_
    rw [integral_add h3.integrableOn (hi3.const_mul 3).integrableOn,
      integral_add (hi1.const_mul _).integrableOn (hi2.const_mul 3).integrableOn,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add hi3.integrableOn hi1.integrableOn]
    have h4 (F : ℂ → ℝ) : 0 ≤ ∫ z in {z : ℂ | z.re ∈ Icc α β}, F z ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have h5 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
    rw [Real.sq_sqrt (h4 _)] at h5
    have h6 := h5.trans add_sq_le
    rw [mul_pow, Real.sq_sqrt (h4 _), Real.sq_sqrt (h4 _)] at h6
    have h7 := h4 fun z => ‖a z‖
    have h8 := h4 fun z => ‖wideOperator S m c a z‖
    have h9 : 0 ≤ C₀ ^ 2 * ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖wideOperator S m c a z‖ ^ 2 := by
      positivity
    have h10 : 0 ≤ A ^ 2 * ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖wideOperator S m c a z‖ ^ 2 := by
      positivity
    linarith
  have hre {v : EuclideanSpace ℂ (Fin d)} (hv : conjVector d v = v) : (v j).im = 0 :=
    conj_eq_iff_im.1 ((conjVector_apply v j).symm.trans (congrArg (fun v => v j) hv))
  have h3 := hside (w := fun z => a z j) (g := g) hr hh0.le hr1
    (isSideWall_left hh0 (hw j) (hw' j) hb hr) (isSideWall_right hh0 (hw j) (hw' j) hb hr)
    (((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp
      ha.contDiff)
    (ha.hasCompactSupport.comp_left (g := fun v : EuclideanSpace ℂ (Fin d) => v j) rfl)
    (fun t => hre (ha.left t)) (fun t => hre (ha.right t)) fun z => rfl
  refine h3.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg r))
  · refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => by positivity)
    rw [hM] at hMh
    linarith
  · have h4 : ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
        ‖fderiv ℝ (fun z => a z j) z I - I * g z‖ ^ 2 =
          ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
            ‖wideOperator S m c a z j‖ ^ 2 := by
      refine setIntegral_congr_fun ((measurableSet_Icc.diff measurableSet_Ioo).preimage
        measurable_re) fun z hz => ?_
      have h5 : z ∉ {z : ℂ | z.re ∈ Icc (0 : ℝ) 1} := fun h => hz.2
        ⟨by linarith [h.1, (hb.left j).2.2], by linarith [h.2, (hb.right j).1, (hb.right j).2.1]⟩
      have h6 : T z = 0 := by simp only [hT, indicator_of_notMem h5, zero_apply]
      beta_reduce
      rw [hD, h6, PiLp.zero_apply, add_zero]
    rw [h4]
    exact le_mul_of_one_le_left (integral_nonneg fun _ => sq_nonneg _) (by norm_num)

end FloerAnalysis
