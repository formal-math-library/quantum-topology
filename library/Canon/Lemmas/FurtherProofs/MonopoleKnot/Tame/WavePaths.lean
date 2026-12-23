/-
Paths of variations that are orthogonal to the gradients of waves.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CosineAlgebra
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CurveTotal
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathValues
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.RationalCombinations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.WaveInvariance

/-!
# Paths of variations orthogonal to waves

Let a path of variations along a path of pairs be orthogonal to the gradients of the products of a
function with waves.  Then certain oscillatory integrals over the path and the circle vanish, for
all combinations of the test functions.  The variations need not be integrable: it is enough that
their products with the function and the derivatives of the function along them are.

## Main result

* `FurtherProofs.MonopoleKnot.PhaseAtlas.integral_eq_zero_of_orthogonal`
-/

open scoped Manifold ContDiff Real
open MeasureTheory Set Manifold MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Differentiation under the integral sign over an interval. -/
private theorem deriv_setIntegral {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2)
    (a b : ℝ) : deriv (fun s => ∫ α in Icc a b, f α s) 0 = ∫ α in Icc a b, deriv (f α) 0 := by
  have hf' : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.2 p.1 := hf.comp (contDiff_snd.prodMk contDiff_fst)
  have h1 := ParametricSetIntegral.fderiv_setIntegral_apply (μ := volume) (w := fun _ => 1)
    (f := fun p : ℝ × ℝ => f p.2 p.1) isOpen_univ uniqueDiffOn_univ
      (isCompact_Icc (a := a) (b := b)) (subset_univ _) continuousOn_const
        (hf'.of_le (by simp)).contDiffOn (mem_univ (0 : ℝ)) 1
  simp only [one_smul, fderiv_apply_one_eq_deriv, univ_prod_univ, fderivWithin_univ] at h1
  rw [h1]
  refine integral_congr_ae (ae_of_all _ fun α => ?_)
  exact (((hf'.differentiable (by simp)) (0, α)).hasFDerivAt.comp_hasDerivAt
    (f := fun s : ℝ => (s, α)) 0 ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv.symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

variable (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {χ : MonopoleFloer.Field Y → ℝ}
  (hχ : IsCosineFamily e fun _ : ℝ × ℝ => χ) {z w : ℝ → MonopoleFloer.Field Y}
  (hz : IsSmoothFamily z) (hw : IsSmoothFamily w)

section Function

variable [Nonempty Y]
include he hχ hz hw

omit [T2Space Y] in
/-- The values of the function near the path are smooth. -/
theorem IsCosineFamily.contDiff_variation :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => χ (z p.1 + p.2 • w p.1) :=
  hχ.contDiff he (s := fun _ => 0) contDiff_const (isSmoothFamily_variation hz hw contDiff_id)

omit [T2Space Y] in
/-- The derivatives of the function along the path of variations are continuous. -/
theorem IsCosineFamily.continuous_deriv :
    Continuous fun p : ℝ × ℝ => deriv (fun a : ℝ => χ (z p.1 + a • w p.1)) 0 :=
  (continuous_deriv_zero (f := fun t a => χ (z t + a • w t))
    (hχ.contDiff_variation he hz hw)).comp continuous_fst

omit [T2Space Y] in
/-- The derivatives of the function along the path of variations are integrable. -/
theorem IsCosineFamily.integrableOn_deriv
    (hd : Integrable fun t => deriv (fun a : ℝ => χ (z t + a • w t)) 0) (a b : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => deriv (fun a : ℝ => χ (z p.1 + a • w p.1)) 0)
      (univ ×ˢ Icc a b) :=
  integrableOn_of_abs_le hd.abs (hχ.continuous_deriv he hz hw) (fun _ => le_rfl) a b

/-- The integral of the derivatives of the products of the function with a family along a path of
variations is continuous in the parameter. -/
private theorem IsCosineFamily.continuous_integral_deriv {f : ℝ × ℝ → MonopoleFloer.Field Y → ℝ}
    (hf : IsCosineFamily e f) (hi : Integrable fun t => χ (z t) * fieldNorm e 0 (w t))
    (hd : Integrable fun t => deriv (fun a : ℝ => χ (z t + a • w t)) 0) {R : ℝ}
    (hR : ∀ t, fieldNorm e 0 (z t) ≤ R) :
    Continuous fun p => ∫ t, deriv (fun a : ℝ => χ (z t + a • w t) * f p (z t + a • w t)) 0 := by
  have h1 : Continuous fun q : (ℝ × ℝ) × ℝ =>
      deriv (fun a : ℝ => χ (z q.2 + a • w q.2) * f q.1 (z q.2 + a • w q.2)) 0 :=
    continuous_deriv_zero (f := fun (q : (ℝ × ℝ) × ℝ) a =>
      χ (z q.2 + a • w q.2) * f q.1 (z q.2 + a • w q.2)) ((hχ.mul he hf).contDiff he
        (s := fun q : ((ℝ × ℝ) × ℝ) × ℝ => q.1.1) (contDiff_fst.comp contDiff_fst)
          (isSmoothFamily_variation hz hw contDiff_snd))
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨B, hB⟩ := hf.exists_abs_le
  obtain ⟨C, hC⟩ := hf.exists_abs_deriv_le he (isCompact_closedBall p₀ 1)
  obtain ⟨C', hC'⟩ := exists_mul_le he hz hR C
  refine continuousAt_of_dominated (bound := fun t =>
    B * |deriv (fun a : ℝ => χ (z t + a • w t)) 0| + C' * |χ (z t) * fieldNorm e 0 (w t)|)
    (.of_forall fun p => (h1.comp (Continuous.prodMk_right p)).aestronglyMeasurable) ?_
      ((hd.abs.const_mul _).add (hi.abs.const_mul _))
        (ae_of_all _ fun t => (h1.comp (Continuous.prodMk_left t)).continuousAt)
  filter_upwards [Metric.closedBall_mem_nhds p₀ one_pos] with p hp
  refine ae_of_all _ fun t => ?_
  have hzt := isSmoothField_slice hz t
  have hwt := isSmoothField_slice hw t
  have hl := isSmoothFamily_add_smul hzt hwt
  have h2 := (((hχ.contDiff he (s := fun _ => 0) contDiff_const hl).differentiable (by simp)
    0).hasDerivAt.fun_mul ((hf.contDiff he (s := fun _ => p) contDiff_const hl).differentiable
      (by simp) 0).hasDerivAt).deriv
  have h3 : |fieldNorm e 0 (w t)| = fieldNorm e 0 (w t) := abs_of_nonneg (Real.sqrt_nonneg _)
  simp only [zero_smul, add_zero] at h2
  rw [h2, abs_mul (χ (z t)), h3, mul_left_comm, mul_comm B]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB p _ hzt) (abs_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hC p hp _ _ hzt hwt).trans (hC' t _ (Real.sqrt_nonneg _)))
      (abs_nonneg _)

end Function

namespace PhaseAtlas

variable (P : PhaseAtlas e) {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0)
include hu hz hw

/-- The derivative of a function multiplied by a wave, as an integral over the phases. -/
private theorem deriv_mul_wave (V : DenseCurve Y P.Test) {t : ℝ}
    (hχ : ContDiff ℝ ∞ fun a : ℝ => χ (z t + a • w t)) (p : ℝ × ℝ) :
    deriv (fun a : ℝ => χ (z t + a • w t) * P.wave he u V p (z t + a • w t)) 0 =
      ∫ α in Icc (-π) π, deriv (fun a : ℝ => χ (z t + a • w t)) 0 *
        Real.cos (P.total he u (V.curve p.1) (Complex.exp (α * Complex.I)) (z t) + p.2) -
      χ (z t) * deriv (fun a : ℝ => P.total he u (V.curve p.1) (Complex.exp (α * Complex.I))
        (z t + a • w t)) 0 *
        Real.sin (P.total he u (V.curve p.1) (Complex.exp (α * Complex.I)) (z t) + p.2) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => P.total he u (V.curve p.1)
      (Complex.exp (q.1 * Complex.I)) (z t + q.2 • w t) :=
    (P.contDiff_total_variation he hu hz hw (V.isSmoothFunctionFamily_curve.contMDiff p.1)).comp
      (f := fun q : ℝ × ℝ => ((t, q.1), q.2)) (by fun_prop)
  have h2 := deriv_setIntegral (f := fun α a => χ (z t + a • w t) * Real.cos (P.total he u
    (V.curve p.1) (Complex.exp (α * Complex.I)) (z t + a • w t) + p.2))
      ((hχ.comp contDiff_snd).mul (Real.contDiff_cos.comp (h1.add contDiff_const))) (-π) π
  simp only [wave, ← integral_const_mul]
  rw [h2]
  refine integral_congr_ae (ae_of_all _ fun α => ?_)
  have h3 := ((hχ.differentiable (by simp)) 0).hasDerivAt
  have h4 : HasDerivAt (fun a : ℝ => P.total he u (V.curve p.1) (Complex.exp (α * Complex.I))
      (z t + a • w t)) _ 0 := (((h1.comp (f := fun a : ℝ => (α, a)) (by fun_prop)).differentiable
        (by simp)) 0).hasDerivAt
  refine ((h3.mul ((h4.add_const p.2).cos)).congr_deriv ?_).deriv
  rw [← h4.deriv]
  simp
  ring

section Function

variable [Nonempty Y] {v : Y → P.Test} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v)
include hχ hv

/-- The products of the function with the derivatives of the integrals of a phase atlas. -/
theorem continuous_mul_deriv_total : Continuous fun p : ℝ × ℝ => χ (z p.1) * deriv (fun a : ℝ =>
    P.total he u v (Complex.exp (p.2 * Complex.I)) (z p.1 + a • w p.1)) 0 := by
  have h1 : Continuous fun t => χ (z t) := by
    simpa [Function.comp_def] using
      (hχ.contDiff_variation he hz hw).continuous.comp (Continuous.prodMk_left 0)
  exact (h1.comp continuous_fst).mul (continuous_deriv_zero (f := fun (p : ℝ × ℝ) a =>
    P.total he u v (Complex.exp (p.2 * Complex.I)) (z p.1 + a • w p.1))
      (P.contDiff_total_variation he hu hz hw hv))

/-- These products are integrable. -/
theorem integrableOn_mul_deriv_total (hi : Integrable fun t => χ (z t) * fieldNorm e 0 (w t))
    {R : ℝ} (hR : ∀ t, fieldNorm e 0 (z t) ≤ R) (a b : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => χ (z p.1) * deriv (fun a : ℝ => P.total he u v
      (Complex.exp (p.2 * Complex.I)) (z p.1 + a • w p.1)) 0) (univ ×ˢ Icc a b) := by
  obtain ⟨C, hC⟩ := P.exists_abs_deriv_total_le he hu hz hw hv hR
  refine integrableOn_of_abs_le (hi.abs.const_mul C)
    (P.continuous_mul_deriv_total he hχ hz hw hu hv) (fun p => ?_) a b
  have h1 : |fieldNorm e 0 (w p.1)| = fieldNorm e 0 (w p.1) := abs_of_nonneg (Real.sqrt_nonneg _)
  rw [abs_mul, abs_mul, h1, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC _ _ (Complex.norm_exp_ofReal_mul_I _).le) (abs_nonneg _)

end Function

variable (V : DenseCurve Y P.Test) {x y : MonopoleFloer.Field Y} (hx : IsSmoothField x)
  (hy : IsSmoothField y) (hzx : TendsToField e atBot z x) (hzy : TendsToField e atTop z y)
  (hi : Integrable fun t => χ (z t) * fieldNorm e 0 (w t))
  (hd : Integrable fun t => deriv (fun a : ℝ => χ (z t + a • w t)) 0)
include hχ hx hy hzx hzy hi hd

/-- The integrals along a path of variations which is orthogonal to the gradients of the products of
`χ` with waves. -/
theorem integral_eq_zero_of_orthogonal {p : ℕ → ℝ × ℝ}
    (hp : Icc 0 1 ×ˢ Icc (-π) π ⊆ closure (range p))
    (h : ∀ j, ∫ t, deriv (fun a : ℝ =>
      χ (z t + a • w t) * P.wave he u V (p j) (z t + a • w t)) 0 = 0)
    (c : ℕ →₀ ℝ) (r : ℝ) :
    ∫ p in univ ×ˢ Icc (-π) π, deriv (fun a : ℝ => χ (z p.1 + a • w p.1)) 0 *
        Real.cos (c.sum (fun n b => b * P.total he u (V.seq n) (Complex.exp (p.2 * Complex.I))
          (z p.1)) + r) -
      χ (z p.1) * c.sum (fun n b => b * deriv (fun a : ℝ => P.total he u (V.seq n)
          (Complex.exp (p.2 * Complex.I)) (z p.1 + a • w p.1)) 0) *
        Real.sin (c.sum (fun n b => b * P.total he u (V.seq n) (Complex.exp (p.2 * Complex.I))
          (z p.1)) + r) = 0 := by
  obtain hY | hY := isEmpty_or_nonempty Y
  · have h0 (f : MonopoleFloer.Field Y → ℝ) (t : ℝ) :
        deriv (fun a : ℝ => f (z t + a • w t)) 0 = 0 := by
      rw [show (fun a : ℝ => f (z t + a • w t)) = fun _ => f (z t) from
        funext fun a => congrArg f (Subsingleton.elim _ _), deriv_const]
    simp [h0 χ, fun n w => h0 (P.total he u (V.seq n) w)]
  have hzs := fun t => isSmoothField_slice hz t
  have hws := fun t => isSmoothField_slice hw t
  obtain ⟨R, hR⟩ := exists_forall_fieldNorm_le he hz hx hy hzx hzy 0
  -- the condition for all waves
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r, ∫ t, deriv (fun a : ℝ => χ (z t + a • w t) *
      P.wave he u V (s, r) (z t + a • w t)) 0 = 0 := fun s hs r => by
    have h2 : Function.Periodic (fun r => P.wave he u V (s, r)) (2 * π) := fun r => by
      funext x
      simp only [wave, ← add_assoc, Real.cos_add_two_pi]
    obtain ⟨r', hr, h3⟩ := h2.exists_mem_Ico Real.two_pi_pos r (-π)
    simp only [h3]
    exact (isClosed_eq (hχ.continuous_integral_deriv he hz hw (P.isCosineFamily_wave he hu V) hi hd
      hR) continuous_const).closure_subset_iff.2 (range_subset_iff.2 h)
        (hp ⟨hs, hr.1, by linarith [hr.2]⟩)
  -- the integrals of the phase atlas and their derivatives
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun t => deriv (fun a : ℝ => χ (z t + a • w t)) 0 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : (Y → P.Test) → ℝ × ℝ → ℝ, F = fun v p =>
    P.total he u v (Complex.exp (p.2 * Complex.I)) (z p.1) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : (Y → P.Test) → ℝ × ℝ → ℝ, D = fun v p => deriv (fun a : ℝ =>
    P.total he u v (Complex.exp (p.2 * Complex.I)) (z p.1 + a • w p.1)) 0 := ⟨_, rfl⟩
  have hF1 {v : Y → P.Test} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v) : Continuous (F v) := by
    simpa [hF, Function.comp_def] using
      (P.contDiff_total_variation he hu hz hw hv).continuous.comp (Continuous.prodMk_left 0)
  have hmi : IntegrableOn (fun p : ℝ × ℝ => m p.1) (univ ×ˢ Icc (-π) π) :=
    hm ▸ hχ.integrableOn_deriv he hz hw hd _ _
  have hDi {v : Y → P.Test} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v) :
      IntegrableOn (fun p => χ (z p.1) * D v p) (univ ×ˢ Icc (-π) π) :=
    hD ▸ P.integrableOn_mul_deriv_total he hχ hz hw hu hv hi hR _ _
  have h3 := integral_cos_sin_eq_zero_of_rational (y := fun n => F (V.seq n))
    (w := fun n p => χ (z p.1) * D (V.seq n) p) (m := fun p => m p.1)
    (fun n => (hF1 (V.contMDiff_seq n)).aestronglyMeasurable)
    (fun n => by
      subst hF
      exact (P.exists_abs_total_le he hu hz (V.contMDiff_seq n) hR).imp fun C hC p =>
        hC _ _ (Complex.norm_exp_ofReal_mul_I _).le)
    (fun n => hDi (V.contMDiff_seq n)) hmi ?_ c r
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) h3
    simp only [hm, hF, hD, Finsupp.mul_sum, mul_left_comm]
  intro c
  obtain ⟨τ₀, h0, h4⟩ := P.exists_total_curve_eq he hu V c
  refine ⟨τ₀, h0, fun τ hτ r => ?_⟩
  obtain ⟨s, hs, h5⟩ := h4 τ hτ
  have hv := V.isSmoothFunctionFamily_curve.contMDiff s
  have h6 (p : ℝ × ℝ) : F (V.curve s) p = τ * c.sum fun n b => b * F (V.seq n) p := by
    simp only [hF, h5 _ _ (hzs _)]
  have h7 (p : ℝ × ℝ) :
      χ (z p.1) * D (V.curve s) p = τ * c.sum fun n b => b * (χ (z p.1) * D (V.seq n) p) := by
    have hd (n : ℕ) : HasDerivAt (fun a : ℝ => P.total he u (V.seq n)
        (Complex.exp (p.2 * Complex.I)) (z p.1 + a • w p.1)) (D (V.seq n) p) 0 := by
      rw [hD]
      exact (((P.contDiff_total_variation he hu hz hw (V.contMDiff_seq n)).comp
        (f := fun a : ℝ => (p, a)) (by fun_prop)).differentiable (by simp) 0).hasDerivAt
    have h8 := ((HasDerivAt.fun_sum fun n (_ : n ∈ c.support) =>
      (hd n).const_mul (c n : ℝ)).const_mul τ).deriv
    have h9 : D (V.curve s) p = τ * ∑ n ∈ c.support, c n * D (V.seq n) p := by
      rw [← h8, hD]
      exact congrArg (deriv · 0) (funext fun a => h5 _ _ (isSmoothField_add_smul (hzs _) (hws _) a))
    rw [h9, mul_left_comm, Finsupp.sum, Finset.mul_sum]
    simp only [mul_left_comm]
  have h8 : IntegrableOn (fun p => m p.1 * Real.cos (F (V.curve s) p + r) -
      χ (z p.1) * D (V.curve s) p * Real.sin (F (V.curve s) p + r)) (univ ×ˢ Icc (-π) π) := by
    have h9 := hF1 hv
    exact (hmi.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun p => Real.abs_cos_le_one _)).sub
      ((hDi hv).mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun p => Real.abs_sin_le_one _))
  simp only [← h6, ← h7]
  rw [Measure.volume_eq_prod] at h8 ⊢
  rw [setIntegral_prod _ h8, setIntegral_univ, ← h1 s hs r]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [hF, hD, hm]
  exact (P.deriv_mul_wave he hz hw hu V ((hχ.contDiff_variation he hz hw).comp
    (f := fun a : ℝ => (t, a)) (by fun_prop)) (s, r)).symm

end PhaseAtlas

end FurtherProofs.MonopoleKnot
