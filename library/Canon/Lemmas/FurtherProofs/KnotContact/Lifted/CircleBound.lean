/-
A bound for the level of a disc at its centre by its area.
-/
import Canon.Lemmas.Gauge.CylinderDecay.BoxHomotopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.ClosedForm.SubmeanValue
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.HalfForms

/-!
# The level of a disc at its centre

Holomorphic maps to the symplectisation of `ST*ℝ³` are given by the logarithm of the length of the
covector, the level and the oriented line.  The first has the density of the area of the lines as
its Laplacian, and by the isoperimetric inequality on circles its mean over a circle exceeds its
value at the centre by at most a multiple of the area.  Up to the area a steep convex function of
the level is subharmonic.  So the level at the centre is bounded by its values on a circle and the
area.

## Main definitions

* `KnotContact.IsLineMap`: the equations of the three functions.
* `KnotContact.lineDensity`: the density of the area.

## Main results

* `KnotContact.abs_integral_inner_le`: the isoperimetric inequality.
* `KnotContact.IsLineMap.circleAverage_log_sub_le`: the bound for the logarithm.
* `KnotContact.IsLineMap.steep_le`: the bound for the level.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace Laplacian

noncomputable section

namespace KnotContact

/-- The functions `s`, `z` and the map `l` that a holomorphic map gives: the logarithm of the
length of the covector, the level and the oriented line. -/
structure IsLineMap (Θ : ℝ × Phase → Phase →L[ℝ] Phase) (Z : ℝ) (s z : ℂ → ℝ) (l : ℂ → Phase)
    (Ω : Set ℂ) : Prop where
  contDiffOn_log : ContDiffOn ℝ ∞ s Ω
  contDiffOn_level : ContDiffOn ℝ ∞ z Ω
  contDiffOn_line : ContDiffOn ℝ ∞ l Ω
  fderiv_log : ∀ w ∈ Ω, ∀ v, fderiv ℝ s w v =
    fderiv ℝ z w (Complex.I * v) - ⟪(l w).1, (fderiv ℝ l w (Complex.I * v)).2⟫
  fderiv_line : ∀ w ∈ Ω, ∀ v, fderiv ℝ l w (Complex.I * v) = Θ (z w / Z, l w) (fderiv ℝ l w v)

/-- The density of the area of a map to the space of lines. -/
def lineDensity (l : ℂ → Phase) (w : ℂ) : ℝ :=
  liouvillePairing (fderiv ℝ l w 1) (fderiv ℝ l w Complex.I)

section Calculus

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} {w : ℂ}

private theorem hasFDerivAt_fderiv_apply (hf : ContDiffAt ℝ 2 f w) (a : ℂ) :
    HasFDerivAt (fun w => fderiv ℝ f w a) ((fderiv ℝ (fderiv ℝ f) w).flip a) w := by
  simpa using ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    |>.clm_apply (hasFDerivAt_const a w)

private theorem laplacian_eq {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f w) {A B : ℂ →L[ℝ] ℝ}
    (hA : HasFDerivAt (fun w => fderiv ℝ f w 1) A w)
    (hB : HasFDerivAt (fun w => fderiv ℝ f w Complex.I) B w) : Δ f w = A 1 + B Complex.I := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  rw [hA.unique (hasFDerivAt_fderiv_apply hf 1), hB.unique (hasFDerivAt_fderiv_apply hf Complex.I)]
  rfl

end Calculus

/-- **Isoperimetric inequality** for the form `⟪y, de⟫` on closed curves. -/
theorem abs_integral_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {y e y' e' : ℝ → E} {T : ℝ} (hT : 0 < T) (hy : ∀ t, HasDerivAt y (y' t) t)
    (he : ∀ t, HasDerivAt e (e' t) t) (hy' : Continuous y') (he' : Continuous e')
    (h : e T = e 0) {q : ℝ → ℝ} (hq : Continuous q) (hyq : ∀ t, ‖y' t‖ ≤ q t)
    (heq : ∀ t, ‖e' t‖ ≤ q t) :
    |∫ t in (0 : ℝ)..T, ⟪y t, e' t⟫| ≤ T * ∫ t in (0 : ℝ)..T, q t ^ 2 := by
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  have h1 : ∫ t in (0 : ℝ)..T, ⟪y t, e' t⟫ = ∫ t in (0 : ℝ)..T, ⟪y t - y 0, e' t⟫ := by
    have h2 : ∫ t in (0 : ℝ)..T, ⟪y 0, e' t⟫ = 0 := by
      have h3 : ∫ t in (0 : ℝ)..T, e' t = e T - e 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t)
          (he'.intervalIntegrable _ _)
      have h4 : ∫ t in (0 : ℝ)..T, ⟪y 0, e' t⟫ = ⟪y 0, ∫ t in (0 : ℝ)..T, e' t⟫ :=
        (innerSL ℝ (y 0)).intervalIntegral_comp_comm (he'.intervalIntegrable 0 T)
      rw [h4, h3, h, sub_self, inner_zero_right]
    simp_rw [inner_sub_left]
    rw [intervalIntegral.integral_sub ((hyc.inner he').intervalIntegrable _ _)
      ((continuous_const.inner he').intervalIntegrable _ _), h2, sub_zero]
  have hq0 (t : ℝ) : 0 ≤ q t := (norm_nonneg _).trans (hyq t)
  have h5 (t : ℝ) (ht : t ∈ Icc 0 T) : ‖y t - y 0‖ ≤ ∫ t in (0 : ℝ)..T, q t := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hy t)
      (hy'.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
    refine (intervalIntegral.integral_mono_on ht.1 (hy'.norm.intervalIntegrable _ _)
      (hq.intervalIntegrable _ _) fun t _ => hyq t).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun t => hq0 t) (hq.intervalIntegrable _ _)
  have h6 : |∫ t in (0 : ℝ)..T, ⟪y t - y 0, e' t⟫| ≤ (∫ t in (0 : ℝ)..T, q t) ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hT.le).trans ?_
    rw [pow_two, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT.le
      (((hyc.sub continuous_const).inner he').norm.intervalIntegrable _ _)
      ((continuous_const.mul hq).intervalIntegrable _ _) fun t ht => ?_
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (h5 t ht) (heq t) (norm_nonneg _)
      ((norm_nonneg _).trans (h5 t ht)))
  rw [h1]
  refine h6.trans ?_
  simpa using Gauge.CylinderDecay.sq_intervalIntegral_le hq hT

/-- A function that is steep and convex for levels of size at most `3 Z`. -/
def steep (σ Z t : ℝ) : ℝ :=
  σ * t + t ^ 2 / (8 * Z)

namespace IsLineMap

variable {Θ : ℝ × Phase → Phase →L[ℝ] Phase} {Z : ℝ} {s z : ℂ → ℝ} {l : ℂ → Phase} {Ω : Set ℂ}
  {w : ℂ}

/-- The logarithm of the length of the covector has the density of the area as its Laplacian. -/
theorem laplacian_log (h : IsLineMap Θ Z s z l Ω) (hΩ : IsOpen Ω) (hw : w ∈ Ω) :
    Δ s w = lineDensity l w := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hs := (h.contDiffOn_log.contDiffAt (hΩ.mem_nhds hw)).of_le h2
  have hz := (h.contDiffOn_level.contDiffAt (hΩ.mem_nhds hw)).of_le h2
  have hl := (h.contDiffOn_line.contDiffAt (hΩ.mem_nhds hw)).of_le h2
  have hl1 := (hl.differentiableAt (by simp)).hasFDerivAt
  have key (a : ℂ) : HasFDerivAt (fun w => fderiv ℝ s w a)
      ((fderiv ℝ (fderiv ℝ z) w).flip (Complex.I * a) -
        ((innerSL ℝ (l w).1).comp ((ContinuousLinearMap.snd ℝ Space Space).comp
          ((fderiv ℝ (fderiv ℝ l) w).flip (Complex.I * a))) +
        (innerSL ℝ (fderiv ℝ l w (Complex.I * a)).2).comp
          ((ContinuousLinearMap.fst ℝ Space Space).comp (fderiv ℝ l w)))) w := by
    have h3 : (fun w => fderiv ℝ s w a) =ᶠ[𝓝 w] fun w => fderiv ℝ z w (Complex.I * a) -
        ⟪(l w).1, (fderiv ℝ l w (Complex.I * a)).2⟫ := by
      filter_upwards [hΩ.mem_nhds hw] with w' hw' using h.fderiv_log w' hw' a
    refine HasFDerivAt.congr_of_eventuallyEq ?_ h3
    refine (hasFDerivAt_fderiv_apply hz _).sub ?_
    refine (hl1.fst.inner ℝ (hasFDerivAt_fderiv_apply hl _).snd).congr_fderiv ?_
    ext v
    simp [real_inner_comm]
  rw [laplacian_eq hs (key 1) (key Complex.I)]
  have h4 := (hz.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  have h5 := (hl.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  simp [lineDensity, liouvillePairing, h4, h5, real_inner_comm]
  ring

/-- The Laplacian of the level. -/
theorem laplacian_level (h : IsLineMap Θ Z s z l Ω) (hΩ : IsOpen Ω) (hw : w ∈ Ω)
    (hΘ : DifferentiableAt ℝ Θ (z w / Z, l w)) : Δ z w =
      ⟪(fderiv ℝ l w 1).1, (fderiv ℝ l w 1).2⟫ +
        ⟪(fderiv ℝ l w Complex.I).1, (fderiv ℝ l w Complex.I).2⟫ +
      ⟪(l w).1, (fderiv ℝ Θ (z w / Z, l w) (fderiv ℝ z w Complex.I / Z, fderiv ℝ l w Complex.I)
          (fderiv ℝ l w 1) - fderiv ℝ Θ (z w / Z, l w) (fderiv ℝ z w 1 / Z, fderiv ℝ l w 1)
            (fderiv ℝ l w Complex.I)).2⟫ := by
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hs := (h.contDiffOn_log.contDiffAt (hΩ.mem_nhds hw)).of_le h2
  have hz := (h.contDiffOn_level.contDiffAt (hΩ.mem_nhds hw)).of_le h2
  have hl := (h.contDiffOn_line.contDiffAt (hΩ.mem_nhds hw)).of_le h2
  have hl1 := (hl.differentiableAt (by simp)).hasFDerivAt
  have hz1 := (hz.differentiableAt (by simp)).hasFDerivAt
  -- the second derivatives of the line
  have hB : HasFDerivAt (fun w => Θ (z w / Z, l w)) ((fderiv ℝ Θ (z w / Z, l w)).comp
      ((Z⁻¹ • fderiv ℝ z w).prod (fderiv ℝ l w))) w := by
    have h3 : HasFDerivAt (fun w => z w / Z) (Z⁻¹ • fderiv ℝ z w) w := by
      simpa only [div_eq_inv_mul] using hz1.const_mul Z⁻¹
    exact hΘ.hasFDerivAt.comp w (h3.prodMk hl1)
  have hlI (a : ℂ) : (fun w => fderiv ℝ l w (Complex.I * a)) =ᶠ[𝓝 w]
      fun w => Θ (z w / Z, l w) (fderiv ℝ l w a) := by
    filter_upwards [hΩ.mem_nhds hw] with w' hw' using h.fderiv_line w' hw' a
  have key (a b : ℂ) : fderiv ℝ (fderiv ℝ l) w b (Complex.I * a) =
      fderiv ℝ Θ (z w / Z, l w) (fderiv ℝ z w b / Z, fderiv ℝ l w b) (fderiv ℝ l w a) +
        Θ (z w / Z, l w) (fderiv ℝ (fderiv ℝ l) w b a) := by
    have h3 := (hasFDerivAt_fderiv_apply hl (Complex.I * a)).unique
      ((hB.clm_apply (hasFDerivAt_fderiv_apply hl a)).congr_of_eventuallyEq (hlI a))
    simpa [div_eq_inv_mul, add_comm] using DFunLike.congr_fun h3 b
  have h3 := key 1 Complex.I
  have h4 := key Complex.I 1
  have h5 := (hl.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  rw [mul_one] at h3
  rw [Complex.I_mul_I, map_neg] at h4
  have h6 : fderiv ℝ (fderiv ℝ l) w 1 1 + fderiv ℝ (fderiv ℝ l) w Complex.I Complex.I =
      fderiv ℝ Θ (z w / Z, l w) (fderiv ℝ z w Complex.I / Z, fderiv ℝ l w Complex.I)
          (fderiv ℝ l w 1) - fderiv ℝ Θ (z w / Z, l w) (fderiv ℝ z w 1 / Z, fderiv ℝ l w 1)
            (fderiv ℝ l w Complex.I) := by
    rw [h3, ← neg_eq_iff_eq_neg.2 h4.symm, h5]
    abel
  -- the first derivatives of the level
  have h7 (a : ℂ) : HasFDerivAt (fun w => fderiv ℝ z w a)
      (((innerSL ℝ (l w).1).comp ((ContinuousLinearMap.snd ℝ Space Space).comp
          ((fderiv ℝ (fderiv ℝ l) w).flip a)) +
        (innerSL ℝ (fderiv ℝ l w a).2).comp
          ((ContinuousLinearMap.fst ℝ Space Space).comp (fderiv ℝ l w))) -
        (fderiv ℝ (fderiv ℝ s) w).flip (Complex.I * a)) w := by
    have h8 : (fun w => fderiv ℝ z w a) =ᶠ[𝓝 w] fun w =>
        ⟪(l w).1, (fderiv ℝ l w a).2⟫ - fderiv ℝ s w (Complex.I * a) := by
      filter_upwards [hΩ.mem_nhds hw] with w' hw'
      rw [h.fderiv_log w' hw', ← mul_assoc, Complex.I_mul_I]
      simp
    refine HasFDerivAt.congr_of_eventuallyEq ?_ h8
    refine HasFDerivAt.sub ?_ (hasFDerivAt_fderiv_apply hs _)
    refine (hl1.fst.inner ℝ (hasFDerivAt_fderiv_apply hl _).snd).congr_fderiv ?_
    ext v
    simp [real_inner_comm]
  rw [laplacian_eq hz (h7 1) (h7 Complex.I), ← h6]
  have h9 := (hs.isSymmSndFDerivAt (by simp)).eq 1 Complex.I
  simp [h9, real_inner_comm, inner_add_right]
  ring

/-- Up to a multiple of the area the Laplacian of the level is small compared with its gradient. -/
theorem abs_laplacian_level_le (h : IsLineMap Θ Z s z l Ω) (hΩ : IsOpen Ω) (hw : w ∈ Ω)
    (hΘ : DifferentiableAt ℝ Θ (z w / Z, l w)) {X M n : ℝ} (hX : ‖(l w).1‖ ≤ X)
    (hM : ‖fderiv ℝ Θ (z w / Z, l w)‖ ≤ M) (hn : ∀ v, ‖fderiv ℝ l w v‖ ≤ n * ‖v‖) (hZ : 0 < Z) :
    |Δ z w| ≤ (2 + 2 * X * M) * n ^ 2 +
      X * M * n * (|fderiv ℝ z w 1| / Z + |fderiv ℝ z w Complex.I| / Z) := by
  have hn1 : ‖fderiv ℝ l w 1‖ ≤ n := by simpa using hn 1
  have hnI : ‖fderiv ℝ l w Complex.I‖ ≤ n := by simpa using hn Complex.I
  have hn0 : 0 ≤ n := (norm_nonneg _).trans hn1
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hX
  have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ Θ (z w / Z, l w))).trans hM
  have key (a b : ℂ) (ha : ‖fderiv ℝ l w a‖ ≤ n) (hb : ‖fderiv ℝ l w b‖ ≤ n) :
      ‖fderiv ℝ Θ (z w / Z, l w) (fderiv ℝ z w a / Z, fderiv ℝ l w a) (fderiv ℝ l w b)‖ ≤
        M * (|fderiv ℝ z w a| / Z + n) * n := by
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ hb (norm_nonneg _)
      (by positivity)))
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hM ?_ (norm_nonneg _) hM0)
    rw [Prod.norm_mk, Real.norm_eq_abs, abs_div, abs_of_pos hZ]
    exact max_le (le_add_of_nonneg_right hn0) (ha.trans (le_add_of_nonneg_left (by positivity)))
  have h1 (a : ℂ) (ha : ‖fderiv ℝ l w a‖ ≤ n) :
      |⟪(fderiv ℝ l w a).1, (fderiv ℝ l w a).2⟫| ≤ n ^ 2 := by
    rw [pow_two]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_fst_le _).trans ha)
      ((norm_snd_le _).trans ha) (norm_nonneg _) hn0)
  rw [h.laplacian_level hΩ hw hΘ]
  refine (abs_add_le _ _).trans ?_
  have h2 := (abs_add_le _ _).trans (add_le_add (h1 1 hn1) (h1 Complex.I hnI))
  have h3 := (abs_real_inner_le_norm (l w).1 _).trans (mul_le_mul hX ((norm_snd_le _).trans
    ((norm_sub_le _ _).trans (add_le_add (key Complex.I 1 hnI hn1) (key 1 Complex.I hn1 hnI))))
      (norm_nonneg _) hX0)
  refine (add_le_add h2 h3).trans_eq ?_
  ring

/-- A convex function of the level is subharmonic up to a multiple of the area. -/
theorem neg_le_laplacian (h : IsLineMap Θ Z s z l Ω) (hΩ : IsOpen Ω) (hw : w ∈ Ω)
    (hΘ : DifferentiableAt ℝ Θ (z w / Z, l w)) {X M n σ : ℝ} (hX : ‖(l w).1‖ ≤ X)
    (hM : ‖fderiv ℝ Θ (z w / Z, l w)‖ ≤ M) (hn : ∀ v, ‖fderiv ℝ l w v‖ ≤ n * ‖v‖) (hZ : 1 ≤ Z)
    (hσ : |σ| = 1) (hz3 : |z w| ≤ 3 * Z) :
    -((4 + 4 * X * M + 8 * (X * M) ^ 2) * n ^ 2) ≤ Δ (fun w => steep σ Z (z w)) w := by
  have hZ0 : 0 < Z := one_pos.trans_le hZ
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hz := (h.contDiffOn_level.contDiffAt (hΩ.mem_nhds hw)).of_le h2
  have hzd (w' : ℂ) (hw' : w' ∈ Ω) : HasFDerivAt z (fderiv ℝ z w') w' :=
    ((h.contDiffOn_level.contDiffAt (hΩ.mem_nhds hw')).differentiableAt (by simp)).hasFDerivAt
  have h3 (a : ℂ) : HasFDerivAt (fun w => fderiv ℝ (fun w => steep σ Z (z w)) w a)
      ((σ + z w / (4 * Z)) • (fderiv ℝ (fderiv ℝ z) w).flip a +
        fderiv ℝ z w a • (4 * Z)⁻¹ • fderiv ℝ z w) w := by
    have h4 : (fun w => fderiv ℝ (fun w => steep σ Z (z w)) w a) =ᶠ[𝓝 w]
        fun w => (σ + z w / (4 * Z)) * fderiv ℝ z w a := by
      filter_upwards [hΩ.mem_nhds hw] with w' hw'
      have h5 : HasFDerivAt (fun w => steep σ Z (z w)) _ w' :=
        ((hzd w' hw').const_mul σ).add (((hzd w' hw').pow 2).mul_const (8 * Z)⁻¹)
      rw [h5.fderiv]
      simp
      field_simp
      ring
    refine HasFDerivAt.congr_of_eventuallyEq ?_ h4
    have h6 := ((hzd w hw).mul_const (4 * Z)⁻¹).const_add σ
    simp only [← div_eq_mul_inv] at h6
    exact h6.mul (hasFDerivAt_fderiv_apply hz a)
  have h4 : ContDiffAt ℝ 2 (fun w => steep σ Z (z w)) w :=
    (contDiffAt_const.mul hz).add ((hz.pow 2).div_const _)
  rw [laplacian_eq h4 (h3 1) (h3 Complex.I)]
  have h5 := h.abs_laplacian_level_le hΩ hw hΘ hX hM hn hZ0
  rw [laplacian_eq hz (hasFDerivAt_fderiv_apply hz 1) (hasFDerivAt_fderiv_apply hz Complex.I)] at h5
  set a := fderiv ℝ z w 1
  set b := fderiv ℝ z w Complex.I
  set L := (fderiv ℝ (fderiv ℝ z) w).flip 1 1 + (fderiv ℝ (fderiv ℝ z) w).flip Complex.I Complex.I
  have h6 : |σ + z w / (4 * Z)| ≤ 7 / 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [hσ, abs_div, abs_of_pos (by positivity : 0 < 4 * Z)]
    have : |z w| / (4 * Z) ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have h7 : -(7 / 4 * ((2 + 2 * X * M) * n ^ 2 + X * M * n * (|a| / Z + |b| / Z))) ≤
      (σ + z w / (4 * Z)) * L := by
    refine (neg_le_neg ?_).trans (neg_abs_le _)
    rw [abs_mul]
    exact mul_le_mul h6 h5 (abs_nonneg _) (by norm_num)
  have hX0 : 0 ≤ X := (norm_nonneg _).trans hX
  have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ Θ (z w / Z, l w))).trans hM
  have h8 (c : ℝ) : 7 / 4 * (X * M * n * (|c| / Z)) ≤
      c ^ 2 / (4 * Z) + 4 * (X * M) ^ 2 * n ^ 2 := by
    have h9 : 7 / 4 * (X * M * n * (|c| / Z)) ≤ (c ^ 2 / 4 + (7 / 4 * (X * M * n)) ^ 2) / Z := by
      rw [← sq_abs c, ← mul_div_assoc, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hZ0.le
      nlinarith [sq_nonneg (|c| / 2 - 7 / 4 * (X * M * n))]
    refine h9.trans ?_
    rw [add_div, div_div]
    refine add_le_add_right ((div_le_self (by positivity) hZ).trans ?_) _
    nlinarith [sq_nonneg (X * M * n)]
  have h9 := h8 a
  have h10 := h8 b
  have h11 : 0 ≤ X * M * n ^ 2 := by positivity
  have h12 := sq_nonneg n
  have h13 : ((σ + z w / (4 * Z)) • (fderiv ℝ (fderiv ℝ z) w).flip 1 +
        a • (4 * Z)⁻¹ • fderiv ℝ z w) 1 +
      ((σ + z w / (4 * Z)) • (fderiv ℝ (fderiv ℝ z) w).flip Complex.I +
        b • (4 * Z)⁻¹ • fderiv ℝ z w) Complex.I =
      (σ + z w / (4 * Z)) * L + a ^ 2 / (4 * Z) + b ^ 2 / (4 * Z) := by
    simp only [add_apply, smul_apply, smul_eq_mul, L, a, b]
    ring
  rw [h13]
  nlinarith

/-- The growth of the logarithm on a circle is bounded by the area on the circle. -/
theorem integral_fderiv_log_le (h : IsLineMap Θ Z s z l Ω) (hΩ : IsOpen Ω) {r c : ℝ} (hr : 0 < r)
    (hc : 0 < c) (hrΩ : sphere (0 : ℂ) r ⊆ Ω)
    (hl : ∀ w ∈ sphere (0 : ℂ) r, ∀ v, c * ‖fderiv ℝ l w v‖ ^ 2 ≤ lineDensity l w * ‖v‖ ^ 2) :
    ∫ t in (0 : ℝ)..2 * Real.pi, fderiv ℝ s (r * Complex.exp (t * Complex.I))
        (Complex.exp (t * Complex.I)) ≤
      2 * Real.pi * c⁻¹ * (r * ∫ t in (0 : ℝ)..2 * Real.pi,
        lineDensity l (r * Complex.exp (t * Complex.I))) := by
  set γ : ℝ → ℂ := fun t => r * Complex.exp (t * Complex.I) with hγ
  have hγm (t : ℝ) : γ t ∈ sphere (0 : ℂ) r := by
    simp [hγ, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
  have hγΩ (t : ℝ) : γ t ∈ Ω := hrΩ (hγm t)
  have hγc : Continuous γ := by fun_prop
  have hγd (t : ℝ) : HasDerivAt γ (Complex.I * γ t) t := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
        (Complex.exp (t * Complex.I) * Complex.I) t := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp.comp_ofReal
    refine (h1.const_mul (r : ℂ)).congr_deriv ?_
    simp only [hγ]
    ring
  have hcf {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}
      (hf : ContDiffOn ℝ ∞ f Ω) : Continuous fun t => fderiv ℝ f (γ t) :=
    (hf.continuousOn_fderiv_of_isOpen hΩ (by simp)).comp_continuous hγc hγΩ
  have hd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}
      (hf : ContDiffOn ℝ ∞ f Ω) (t : ℝ) :
      HasDerivAt (fun t => f (γ t)) (fderiv ℝ f (γ t) (Complex.I * γ t)) t :=
    ((hf.contDiffAt (hΩ.mem_nhds (hγΩ t))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hγd t)
  have hIγ : Continuous fun t => Complex.I * γ t := by fun_prop
  have hlI := (hcf h.contDiffOn_line).clm_apply hIγ
  have h2π : γ (2 * Real.pi) = γ 0 := by simp [hγ]
  have hdc : Continuous fun t => lineDensity l (γ t) := by
    have h1 := (hcf h.contDiffOn_line).clm_apply (continuous_const (y := (1 : ℂ)))
    have h2 := (hcf h.contDiffOn_line).clm_apply (continuous_const (y := Complex.I))
    exact (h1.snd.inner h2.fst).sub (h2.snd.inner h1.fst)
  have hd0 (t : ℝ) : 0 ≤ lineDensity l (γ t) := by
    have := (by positivity : 0 ≤ c * ‖fderiv ℝ l (γ t) 1‖ ^ 2).trans (hl _ (hγm t) 1)
    simpa using this
  have hq (t : ℝ) : ‖fderiv ℝ l (γ t) (Complex.I * γ t)‖ ≤ r * √(c⁻¹ * lineDensity l (γ t)) := by
    have h1 := hl _ (hγm t) (Complex.I * γ t)
    rw [norm_mul, Complex.norm_I, one_mul, mem_sphere_zero_iff_norm.1 (hγm t)] at h1
    rw [← Real.sqrt_sq hr.le, ← Real.sqrt_mul (sq_nonneg r)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [show r ^ 2 * (c⁻¹ * lineDensity l (γ t)) = lineDensity l (γ t) * r ^ 2 / c by ring,
      le_div_iff₀' hc]
    exact h1
  have h1 := abs_integral_inner_le (y := fun t => (l (γ t)).1) (e := fun t => (l (γ t)).2)
    (T := 2 * Real.pi) (by positivity) (fun t => (hd h.contDiffOn_line t).fst)
    (fun t => (hd h.contDiffOn_line t).snd) hlI.fst hlI.snd (by simp only [h2π])
    (q := fun t => r * √(c⁻¹ * lineDensity l (γ t))) (by fun_prop)
    (fun t => (norm_fst_le _).trans (hq t)) fun t => (norm_snd_le _).trans (hq t)
  have h2 : ∫ t in (0 : ℝ)..2 * Real.pi, (r * √(c⁻¹ * lineDensity l (γ t))) ^ 2 =
      r ^ 2 * c⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, lineDensity l (γ t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have : 0 ≤ c⁻¹ * lineDensity l (γ t) := mul_nonneg (by positivity) (hd0 t)
    simp only [mul_pow, Real.sq_sqrt this, mul_assoc]
  have h3 : ∫ t in (0 : ℝ)..2 * Real.pi, fderiv ℝ z (γ t) (Complex.I * γ t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd h.contDiffOn_level t)
      (((hcf h.contDiffOn_level).clm_apply hIγ).intervalIntegrable _ _), h2π, sub_self]
  have h4 : r * ∫ t in (0 : ℝ)..2 * Real.pi, fderiv ℝ s (γ t) (Complex.exp (t * Complex.I)) =
      -∫ t in (0 : ℝ)..2 * Real.pi, ⟪(l (γ t)).1, (fderiv ℝ l (γ t) (Complex.I * γ t)).2⟫ := by
    have h5 := intervalIntegral.integral_sub
      (((hcf h.contDiffOn_level).clm_apply hIγ).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      ((((h.contDiffOn_line.continuousOn.comp_continuous hγc hγΩ).fst).inner
        hlI.snd).intervalIntegrable 0 (2 * Real.pi))
    rw [h3, zero_sub] at h5
    refine Eq.trans ?_ h5
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Function.comp_apply]
    rw [← h.fderiv_log _ (hγΩ t), ← smul_eq_mul, ← map_smul]
    simp [hγ]
  rw [h2] at h1
  have h5 := (neg_le_abs _).trans h1
  rw [← h4] at h5
  refine le_of_mul_le_mul_left (h5.trans_eq ?_) hr
  ring

/-- **The growth of the logarithm is bounded by the area**: its mean over a circle exceeds its value
at the centre by at most a multiple of the area of the disc. -/
theorem circleAverage_log_sub_le (h : IsLineMap Θ Z s z l Ω) (hΩ : IsOpen Ω) {R c : ℝ} (hR : 0 < R)
    (hc : 0 < c) (hRΩ : closedBall (0 : ℂ) R ⊆ Ω)
    (hl : ∀ w ∈ closedBall (0 : ℂ) R, ∀ v,
      c * ‖fderiv ℝ l w v‖ ^ 2 ≤ lineDensity l w * ‖v‖ ^ 2) :
    Real.circleAverage s 0 R - s 0 ≤ c⁻¹ * ∫ w in ball (0 : ℂ) R, lineDensity l w := by
  set P : ℝ × ℝ → ℂ := fun q => q.1 * Complex.exp (q.2 * Complex.I) with hP
  have hPc : Continuous P := by fun_prop
  have hPm (q : ℝ × ℝ) (hq : q ∈ Icc 0 R ×ˢ univ) : P q ∈ closedBall (0 : ℂ) R := by
    simpa [hP, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hq.1.1] using hq.1.2
  have hPΩ : MapsTo P (Icc 0 R ×ˢ univ) Ω := fun q hq => hRΩ (hPm q hq)
  have hcf {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}
      (hf : ContDiffOn ℝ ∞ f Ω) : ContinuousOn (fderiv ℝ f) Ω :=
    hf.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hdc : ContinuousOn (lineDensity l) Ω := by
    have h1 := (hcf h.contDiffOn_line).clm_apply (continuousOn_const (c := (1 : ℂ)))
    have h2 := (hcf h.contDiffOn_line).clm_apply (continuousOn_const (c := Complex.I))
    exact (h1.snd.inner h2.fst).sub (h2.snd.inner h1.fst)
  -- the two functions in polar coordinates
  set F : ℝ → ℝ → ℝ := fun r t => fderiv ℝ s (r * Complex.exp (t * Complex.I))
    (Complex.exp (t * Complex.I)) with hF
  set G : ℝ → ℝ → ℝ := fun r t => r * lineDensity l (r * Complex.exp (t * Complex.I)) with hG
  have hFc : ContinuousOn (Function.uncurry F) (Icc 0 R ×ˢ univ) :=
    ((hcf h.contDiffOn_log).comp hPc.continuousOn hPΩ).clm_apply
      (Continuous.continuousOn (by fun_prop))
  have hGc : ContinuousOn (Function.uncurry G) (Icc 0 R ×ˢ univ) :=
    continuousOn_fst.mul (hdc.comp hPc.continuousOn hPΩ)
  have hint {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc 0 R ×ˢ univ)) (a b : ℝ) :
      IntegrableOn (Function.uncurry F) (uIoc 0 R ×ˢ uIoc a b) := by
    refine ((hF.mono (prod_mono le_rfl (subset_univ (uIcc a b)))).integrableOn_compact
      (isCompact_Icc.prod isCompact_uIcc)).mono_set ?_
    rw [uIoc_of_le hR.le]
    exact prod_mono Ioc_subset_Icc_self uIoc_subset_uIcc
  have hint1 {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Icc 0 R ×ˢ univ)) (a b : ℝ)
      (hab : a ≤ b) : IntervalIntegrable (fun r => ∫ t in a..b, F r t) volume 0 R := by
    have h1 := hint hF a b
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
    rw [intervalIntegrable_iff]
    simp_rw [intervalIntegral.integral_of_le hab]
    have h2 := h1.integral_prod_left
    rwa [uIoc_of_le hab] at h2
  -- the mean over the circle
  have hA : ∫ t in (0 : ℝ)..2 * Real.pi, (s (R * Complex.exp (t * Complex.I)) - s 0) =
      ∫ r in (0 : ℝ)..R, ∫ t in (0 : ℝ)..2 * Real.pi, F r t := by
    rw [intervalIntegral_intervalIntegral_swap (hint hFc _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h1 (r : ℝ) (hr : r ∈ uIcc 0 R) :
        HasDerivAt (fun r : ℝ => s (r * Complex.exp (t * Complex.I))) (F r t) r := by
      rw [uIcc_of_le hR.le] at hr
      have h2 := ((h.contDiffOn_log.contDiffAt (hΩ.mem_nhds (hPΩ (x := (r, t))
        ⟨hr, mem_univ t⟩))).differentiableAt (by simp)).hasFDerivAt
      have h3 : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.exp (t * Complex.I))
          (Complex.exp (t * Complex.I)) r := by
        simpa using ((hasDerivAt_id (r : ℂ)).mul_const (Complex.exp (t * Complex.I))).comp_ofReal
      exact h2.comp_hasDerivAt r h3
    have h2 : ContinuousOn (fun r => F r t) (uIcc 0 R) := by
      rw [uIcc_of_le hR.le]
      exact hFc.comp (f := fun r => (r, t)) (by fun_prop) fun r hr => ⟨hr, mem_univ t⟩
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h2.intervalIntegrable
    simpa using h3.symm
  have hB : ∫ r in (0 : ℝ)..R, ∫ t in (0 : ℝ)..2 * Real.pi, F r t ≤
      2 * Real.pi * c⁻¹ * ∫ r in (0 : ℝ)..R, ∫ t in (0 : ℝ)..2 * Real.pi, G r t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hR.le (hint1 hFc _ _ (by positivity))
      ((hint1 hGc _ _ (by positivity)).const_mul _) fun r hr => ?_
    have h1 : sphere (0 : ℂ) r ⊆ closedBall 0 R :=
      sphere_subset_closedBall.trans (closedBall_subset_closedBall hr.2.le)
    have h2 := h.integral_fderiv_log_le hΩ hr.1 hc (h1.trans hRΩ) fun w hw => hl w (h1 hw)
    rwa [← intervalIntegral.integral_const_mul] at h2
  have hC : ∫ r in (0 : ℝ)..R, ∫ t in (0 : ℝ)..2 * Real.pi, G r t =
      ∫ w in ball (0 : ℂ) R, lineDensity l w := by
    have h1 := Compactness.setIntegral_polar (x := 0) (W := ball (0 : ℂ) R)
      (Q := Ioo 0 R ×ˢ Ioo (-Real.pi) Real.pi) measurableSet_ball
      (measurableSet_Ioo.prod measurableSet_Ioo) (fun q hq => ⟨hq.1.1, hq.2⟩) (fun q hq => by
        have h0 : 0 < q.1 := hq.1
        simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos h0, h0, hq.2.1, hq.2.2]) (lineDensity l)
    simp only [Complex.ofReal_zero, zero_add] at h1
    rw [h1, Measure.volume_eq_prod, setIntegral_prod]
    · rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hper : Function.Periodic (G r) (2 * Real.pi) := fun t => by
        have : Complex.exp ((t + 2 * Real.pi : ℝ) * Complex.I) = Complex.exp (t * Complex.I) := by
          rw [Complex.ofReal_add, add_mul]
          simpa using Complex.exp_periodic (t * Complex.I)
        simp only [hG, this]
      have h2 := hper.intervalIntegral_add_eq 0 (-Real.pi)
      rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h2
      simp only
      rw [h2, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo]
    · have h2 := hint hGc (-Real.pi) Real.pi
      rw [uIoc_of_le hR.le, uIoc_of_le (by linarith [Real.pi_pos])] at h2
      exact h2.mono_set (prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self)
  have h1 : Real.circleAverage s 0 R - s 0 = (2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..2 * Real.pi, (s (R * Complex.exp (t * Complex.I)) - s 0) := by
    have h2 : Continuous fun t : ℝ => s (R * Complex.exp (t * Complex.I)) :=
      h.contDiffOn_log.continuousOn.comp_continuous (by fun_prop)
        fun t => hPΩ (x := (R, t)) ⟨right_mem_Icc.2 hR.le, mem_univ t⟩
    rw [intervalIntegral.integral_sub (h2.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
    simp [Real.circleAverage, circleMap, mul_sub]
    field_simp
  rw [h1, hA, inv_mul_le_iff₀ (by positivity), ← hC]
  exact hB.trans_eq (by ring)

/-- **The level at the centre of a disc** exceeds its values on a circle by at most a multiple of
the area, up to a steep function of the level. -/
theorem steep_le (h : IsLineMap Θ Z s z l Ω) (hΩ : IsOpen Ω) {R c X M σ : ℝ} (hR : 0 < R)
    (hc : 0 < c) (hRΩ : closedBall (0 : ℂ) R ⊆ Ω)
    (hl : ∀ w ∈ closedBall (0 : ℂ) R, ∀ v,
      c * ‖fderiv ℝ l w v‖ ^ 2 ≤ lineDensity l w * ‖v‖ ^ 2)
    (hΘ : ∀ w ∈ ball (0 : ℂ) R, DifferentiableAt ℝ Θ (z w / Z, l w))
    (hM : ∀ w ∈ ball (0 : ℂ) R, ‖fderiv ℝ Θ (z w / Z, l w)‖ ≤ M)
    (hX : ∀ w ∈ ball (0 : ℂ) R, ‖(l w).1‖ ≤ X) (hz3 : ∀ w ∈ ball (0 : ℂ) R, |z w| ≤ 3 * Z)
    (hZ : 1 ≤ Z) (hσ : |σ| = 1) :
    steep σ Z (z 0) ≤ Real.circleAverage (fun w => steep σ Z (z w)) 0 R +
      (4 + 4 * X * M + 8 * (X * M) ^ 2) / c ^ 2 * ∫ w in ball (0 : ℂ) R, lineDensity l w := by
  set K := 4 + 4 * X * M + 8 * (X * M) ^ 2 with hK
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hK0 : 0 ≤ K := by
    have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0 h0)
    have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ Θ (z 0 / Z, l 0))).trans (hM 0 h0)
    positivity
  have hg : ContDiffOn ℝ ∞ (fun w => steep σ Z (z w)) Ω :=
    (contDiffOn_const.mul h.contDiffOn_level).add ((h.contDiffOn_level.pow 2).div_const _)
  have key := FloerAnalysis.le_circleAverage_of_le_laplacian (c := 0)
    (k := (fun w => steep σ Z (z w)) + (K / c) • s) finite_empty hR
    ((hg.continuousOn.add (h.contDiffOn_log.continuousOn.const_smul _)).mono hRΩ) fun w hw _ => ?_
  · have h3 (f : ℂ → ℝ) (hf : ContinuousOn f Ω) : CircleIntegrable f 0 R := by
      refine ContinuousOn.circleIntegrable hR.le (hf.mono ?_)
      exact sphere_subset_closedBall.trans hRΩ
    have h4 := h.circleAverage_log_sub_le hΩ hR hc hRΩ hl
    rw [Real.circleAverage_add (h3 _ hg.continuousOn)
      (h3 _ (h.contDiffOn_log.continuousOn.const_smul _)), Real.circleAverage_smul] at key
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, zero_div, add_zero] at key
    have h5 := mul_le_mul_of_nonneg_left h4 (div_nonneg hK0 hc.le)
    have h6 : K / c * (c⁻¹ * ∫ w in ball (0 : ℂ) R, lineDensity l w) =
        K / c ^ 2 * ∫ w in ball (0 : ℂ) R, lineDensity l w := by
      field_simp
    linarith
  · have hwΩ := hRΩ (ball_subset_closedBall hw)
    have h3 := (hg.contDiffAt (hΩ.mem_nhds hwΩ)).of_le h2
    have h4 := (h.contDiffOn_log.contDiffAt (hΩ.mem_nhds hwΩ)).of_le h2
    have h8 : ContDiffAt ℝ 2 ((K / c) • s) w := h4.const_smul (K / c)
    refine ⟨h3.add h8, ?_⟩
    have hd0 : 0 ≤ lineDensity l w := by
      have := (by positivity : 0 ≤ c * ‖fderiv ℝ l w 1‖ ^ 2).trans
        (hl _ (ball_subset_closedBall hw) 1)
      simpa using this
    have h5 (v : ℂ) : ‖fderiv ℝ l w v‖ ≤ √(lineDensity l w / c) * ‖v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_mul_eq_mul_div, le_div_iff₀' hc]
      exact hl _ (ball_subset_closedBall hw) v
    have h6 := h.neg_le_laplacian hΩ hwΩ (hΘ w hw) (hX w hw) (hM w hw) h5 hZ hσ (hz3 w hw)
    rw [Real.sq_sqrt (by positivity)] at h6
    rw [h3.laplacian_add h8, InnerProductSpace.laplacian_smul _ h4,
      h.laplacian_log hΩ hwΩ]
    simp only [smul_eq_mul]
    have h7 : K * (lineDensity l w / c) = K / c * lineDensity l w := by ring
    linarith

end IsLineMap

end KnotContact

end
