/-
The integral of the cubic form of a map to the invertible elements of an algebra under homotopies.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The cubic form of a map to a linear group

Let `g` be a smooth map from a vector space to the invertible elements of a Banach algebra with a
trace `T`, and let `a = g⁻¹ dg`.  The three-form `T (a ∧ a ∧ a)` is closed.  So its integral over a
three-space does not change when `g` moves within a ball.

## Main results

* `Published2.FramingAtInfinity.fderiv_cubic`: the form is closed.
* `Published2.FramingAtInfinity.integral_cubic_eq`: homotopic maps have the same integral.
-/

open Set MeasureTheory
open scoped ContDiff Interval

noncomputable section

namespace Published2.FramingAtInfinity

variable {W A : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedRing A] [NormedAlgebra ℝ A]

/-- The value `g⁻¹ ∂_u g` of the logarithmic derivative. -/
def logDeriv (g : W → A) (u p : W) : A := Ring.inverse (g p) * fderiv ℝ g p u

/-- The three-form `T (a ∧ a ∧ a)` of `a = g⁻¹ dg`, divided by three. -/
def cubic (T : A →L[ℝ] ℝ) (g : W → A) (u v w p : W) : ℝ :=
  T (logDeriv g u p * (logDeriv g v p * logDeriv g w p)) -
    T (logDeriv g u p * (logDeriv g w p * logDeriv g v p))

/-- The quartic terms in the exterior derivative of the cubic form cancel, and so do the terms with
a second derivative. -/
theorem cubic_identity {T : A →L[ℝ] ℝ} (hT : ∀ x y, T (x * y) = T (y * x))
    (a b c d Sab Sac Sad Sbc Sbd Scd : A) :
    (T ((Sab - a * b) * (c * d) + b * ((Sac - a * c) * d + c * (Sad - a * d))) -
      T ((Sab - a * b) * (d * c) + b * ((Sad - a * d) * c + d * (Sac - a * c)))) =
    (T ((Sab - b * a) * (c * d) + a * ((Sbc - b * c) * d + c * (Sbd - b * d))) -
      T ((Sab - b * a) * (d * c) + a * ((Sbd - b * d) * c + d * (Sbc - b * c)))) +
    (T ((Sac - c * a) * (d * b) + a * ((Scd - c * d) * b + d * (Sbc - c * b))) -
      T ((Sac - c * a) * (b * d) + a * ((Sbc - c * b) * d + b * (Scd - c * d)))) +
    (T ((Sad - d * a) * (b * c) + a * ((Sbd - d * b) * c + b * (Scd - d * c))) -
      T ((Sad - d * a) * (c * b) + a * ((Scd - d * c) * b + c * (Sbd - d * b)))) := by
  have h3 : ∀ x y z, T (x * (y * z)) = T (y * (z * x)) := fun x y z => by
    rw [hT, mul_assoc]
  have h4 : ∀ x y z w, T (x * (y * (z * w))) = T (y * (z * (w * x))) := fun x y z w => by
    rw [hT, mul_assoc, mul_assoc]
  simp only [mul_add, mul_sub, sub_mul, map_add, map_sub, mul_assoc]
  linear_combination h3 b Sac d + h3 b c Sad + h3 c Sad b - h4 b c a d - h3 b Sad c -
    h3 b d Sac - h3 d Sac b + h4 b d a c - h4 c a b d + h4 d a b c

variable [CompleteSpace A] {g : W → A} {T : A →L[ℝ] ℝ}

/-- The logarithmic derivative is smooth. -/
theorem contDiff_logDeriv (hg : ContDiff ℝ ∞ g) (hu : ∀ p, IsUnit (g p)) (u : W) :
    ContDiff ℝ ∞ (logDeriv g u) := by
  have hi : ContDiff ℝ ∞ fun p => Ring.inverse (g p) := contDiff_iff_contDiffAt.2 fun p => by
    obtain ⟨U, hU⟩ := hu p
    exact ContDiffAt.comp p (hU ▸ contDiffAt_ringInverse ℝ U) hg.contDiffAt
  exact hi.mul ((hg.fderiv_right (by simp)).clm_apply contDiff_const)

/-- The cubic form is smooth. -/
theorem contDiff_cubic (hg : ContDiff ℝ ∞ g) (hu : ∀ p, IsUnit (g p)) (u v w : W) :
    ContDiff ℝ ∞ (cubic T g u v w) := by
  have h := contDiff_logDeriv hg hu
  exact (T.contDiff.comp ((h u).mul ((h v).mul (h w)))).sub
    (T.contDiff.comp ((h u).mul ((h w).mul (h v))))

/-- The derivative of a smooth function along a line. -/
theorem hasDerivAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : W → F}
    (hf : ContDiff ℝ ∞ f) (p v : W) :
    HasDerivAt (fun s : ℝ => f (p + s • v)) (fderiv ℝ f p v) 0 := by
  have hl : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h := (hf.differentiable (by simp) (p + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hl
  rwa [zero_smul, add_zero] at h

/-- The derivative of the logarithmic derivative. -/
theorem fderiv_logDeriv (hg : ContDiff ℝ ∞ g) (hu : ∀ p, IsUnit (g p)) (u v p : W) :
    fderiv ℝ (logDeriv g u) p v =
      Ring.inverse (g p) * fderiv ℝ (fderiv ℝ g) p v u - logDeriv g v p * logDeriv g u p := by
  obtain ⟨U, hU⟩ := hu p
  have h0 : g p = g (p + (0 : ℝ) • v) := by rw [zero_smul, add_zero]
  have hi : HasDerivAt (fun s : ℝ => Ring.inverse (g (p + s • v)))
      (-(Ring.inverse (g p) * fderiv ℝ g p v * Ring.inverse (g p))) 0 := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) U
    rw [hU, h0] at h
    refine (h.comp_hasDerivAt 0 (hasDerivAt_line hg p v)).congr_deriv ?_
    rw [← hU, Ring.inverse_unit]
    simp
  have hd : HasDerivAt (fun s : ℝ => fderiv ℝ g (p + s • v) u) (fderiv ℝ (fderiv ℝ g) p v u) 0 :=
    (ContinuousLinearMap.apply ℝ A u).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_line (hg.fderiv_right (by simp)) p v)
  refine (hasDerivAt_line (contDiff_logDeriv hg hu u) p v).unique ((hi.mul hd).congr_deriv ?_)
  rw [zero_smul, add_zero, logDeriv, logDeriv]
  noncomm_ring

/-- The derivative of the cubic form. -/
theorem fderiv_cubic_apply (hg : ContDiff ℝ ∞ g) (hu : ∀ p, IsUnit (g p)) (u v w t p : W) :
    fderiv ℝ (cubic T g u v w) p t =
      T (fderiv ℝ (logDeriv g u) p t * (logDeriv g v p * logDeriv g w p) +
        logDeriv g u p * (fderiv ℝ (logDeriv g v) p t * logDeriv g w p +
          logDeriv g v p * fderiv ℝ (logDeriv g w) p t)) -
      T (fderiv ℝ (logDeriv g u) p t * (logDeriv g w p * logDeriv g v p) +
        logDeriv g u p * (fderiv ℝ (logDeriv g w) p t * logDeriv g v p +
          logDeriv g w p * fderiv ℝ (logDeriv g v) p t)) := by
  have h := fun u => hasDerivAt_line (contDiff_logDeriv hg hu u) p t
  refine (hasDerivAt_line (contDiff_cubic hg hu u v w) p t).unique
    (((T.hasFDerivAt.comp_hasDerivAt 0 ((h u).mul ((h v).mul (h w)))).sub
      (T.hasFDerivAt.comp_hasDerivAt 0 ((h u).mul ((h w).mul (h v))))).congr_deriv ?_)
  simp only [Pi.mul_apply, zero_smul, add_zero]

/-- **The cubic form is closed.** -/
theorem fderiv_cubic (hT : ∀ x y, T (x * y) = T (y * x)) (hg : ContDiff ℝ ∞ g)
    (hu : ∀ p, IsUnit (g p)) (t x y z p : W) :
    fderiv ℝ (cubic T g x y z) p t = fderiv ℝ (cubic T g t y z) p x +
      fderiv ℝ (cubic T g t z x) p y + fderiv ℝ (cubic T g t x y) p z := by
  have hs : ∀ v w, fderiv ℝ (fderiv ℝ g) p v w = fderiv ℝ (fderiv ℝ g) p w v :=
    (hg.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)).eq
  simp only [fderiv_cubic_apply hg hu, fderiv_logDeriv hg hu]
  rw [hs x t, hs y t, hs z t, hs y x, hs z x, hs z y]
  exact cubic_identity hT _ _ _ _ _ _ _ _ _ _

section Integral

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : ℝ}

/-- A function that is constant far away has derivative zero there. -/
theorem fderiv_eq_zero_of_lt {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {F : ℝ × V → B}
    {c : B} (hR : ∀ t x, R < ‖x‖ → F (t, x) = c) {t : ℝ} {x : V} (hx : R < ‖x‖) :
    fderiv ℝ F (t, x) = 0 := by
  have h : F =ᶠ[nhds (t, x)] fun _ => c := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hx] with q hq
    exact hR q.1 q.2 hq
  rw [h.fderiv_eq, fderiv_const_apply]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
  [μ.IsAddHaarMeasure]

/-- The derivative in a direction of the slice has integral zero. -/
theorem integral_fderiv_slice_eq_zero {F : ℝ × V → ℝ} (hF : ContDiff ℝ ∞ F)
    (hR : ∀ t x, R < ‖x‖ → F (t, x) = 0) (t : ℝ) (v : V) :
    ∫ x, fderiv ℝ F (t, x) (0, v) ∂μ = 0 := by
  have hf : ContDiff ℝ ∞ fun x => F (t, x) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hc : HasCompactSupport fun x => F (t, x) :=
    HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => hR t x (by simpa using hx)
  have hd : ∀ x, fderiv ℝ (fun x => F (t, x)) x v = fderiv ℝ F (t, x) (0, v) := fun x =>
    congrArg (fun L : V →L[ℝ] ℝ => L v) ((hF.differentiable (by simp) (t, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)).fderiv
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (v := v)
    (f := fun _ : V => (1 : ℝ)) (g := fun x => F (t, x)) (by simp)
    (by simpa using ((hf.continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v))
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable (by simp) x)
  simpa [hd] using h

/-- The integrals of the cubic form over two slices agree. -/
theorem integral_cubic_slice_eq {g : ℝ × V → A} (hT : ∀ x y, T (x * y) = T (y * x))
    (hg : ContDiff ℝ ∞ g) (hu : ∀ p, IsUnit (g p)) (h1 : ∀ t x, R < ‖x‖ → g (t, x) = 1) (x y z : V)
    (a b : ℝ) :
    ∫ p, cubic T g (0, x) (0, y) (0, z) (b, p) ∂μ =
      ∫ p, cubic T g (0, x) (0, y) (0, z) (a, p) ∂μ := by
  have hz : ∀ u v w t p, R < ‖p‖ → cubic T g u v w (t, p) = 0 := fun u v w t p hp => by
    simp [cubic, logDeriv, fderiv_eq_zero_of_lt h1 hp]
  have hc : ContDiff ℝ ∞ (cubic T g (0, x) (0, y) (0, z)) := contDiff_cubic hg hu _ _ _
  set D : ℝ × V → ℝ := fun q => fderiv ℝ (cubic T g (0, x) (0, y) (0, z)) q (1, 0)
  have hD : Continuous D := (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable (Function.uncurry fun t p => D (t, p))
      ((volume.restrict (Ι a b)).prod μ) := by
    have hK : IsCompact (uIcc a b ×ˢ Metric.closedBall (0 : V) R) :=
      isCompact_uIcc.prod (isCompact_closedBall 0 R)
    have h := (hD.continuousOn.integrableOn_compact (μ := volume.prod μ) hK).of_forall_sdiff_eq_zero
      (t := Ι a b ×ˢ univ) (measurableSet_uIoc.prod .univ) fun q hq => by
        have hq' : R < ‖q.2‖ := not_le.1 fun h => hq.2 ⟨uIoc_subset_uIcc hq.1.1, by simpa using h⟩
        simp only [D]
        rw [show q = (q.1, q.2) from rfl, fderiv_eq_zero_of_lt (hz _ _ _) hq']
        rfl
    rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
  have h0 : ∀ t, ∫ p, D (t, p) ∂μ = 0 := fun t => by
    have hI : ∀ (u v w : ℝ × V) (d : V),
        Integrable (fun p => fderiv ℝ (cubic T g u v w) (t, p) (0, d)) μ := fun u v w d => by
      have hd := ((contDiff_cubic (T := T) hg hu u v w).continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := ((0, d) : ℝ × V)))
      refine (hd.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall 0 R) fun p hp => ?_)
      show fderiv ℝ _ (t, p) (0, d) = 0
      rw [fderiv_eq_zero_of_lt (hz u v w) (by simpa using hp)]
      rfl
    simp only [D, fderiv_cubic hT hg hu (1, 0)]
    rw [integral_add (by exact (hI _ _ _ _).add (hI _ _ _ _)) (hI _ _ _ _),
      integral_add (hI _ _ _ _) (hI _ _ _ _),
      integral_fderiv_slice_eq_zero μ (contDiff_cubic hg hu _ _ _) (hz _ _ _),
      integral_fderiv_slice_eq_zero μ (contDiff_cubic hg hu _ _ _) (hz _ _ _),
      integral_fderiv_slice_eq_zero μ (contDiff_cubic hg hu _ _ _) (hz _ _ _), add_zero, add_zero]
  have hint : ∀ t, Integrable (fun p => cubic T g (0, x) (0, y) (0, z) (t, p)) μ := fun t =>
    (hc.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 R) fun p hp =>
        hz _ _ _ t p (by simpa using hp))
  rw [← sub_eq_zero, ← integral_sub (hint b) (hint a)]
  have hFTC : ∀ p, cubic T g (0, x) (0, y) (0, z) (b, p) - cubic T g (0, x) (0, y) (0, z) (a, p) =
      ∫ t in a..b, D (t, p) := fun p => by
    have hl : ∀ t : ℝ, HasDerivAt (fun t => (t, p)) ((1, 0) : ℝ × V) t := fun t =>
      (hasDerivAt_id t).prodMk (hasDerivAt_const t p)
    have hd : ∀ t, HasDerivAt (fun t => cubic T g (0, x) (0, y) (0, z) (t, p)) (D (t, p)) t :=
      fun t => by
        have h := (hc.differentiable (by simp) (t, p)).hasFDerivAt
        exact h.comp_hasDerivAt t (hl t)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((hD.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)).symm
  simp only [hFTC]
  rw [← intervalIntegral_integral_swap hi]
  simp [h0]

omit [CompleteSpace A] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The cubic form in directions of a slice is that of the slice. -/
theorem cubic_slice {g : ℝ × V → A} (hg : ContDiff ℝ ∞ g) (x y z : V) (t : ℝ) (p : V) :
    cubic T g (0, x) (0, y) (0, z) (t, p) = cubic T (fun q => g (t, q)) x y z p := by
  have h : ∀ v : V, logDeriv g (0, v) (t, p) = logDeriv (fun q => g (t, q)) v p := fun v =>
    congrArg (fun L : V →L[ℝ] A => Ring.inverse (g (t, p)) * L v)
      ((hg.differentiable (by simp) (t, p)).hasFDerivAt.comp p
        (hasFDerivAt_prodMk_right t p)).fderiv.symm
  simp only [cubic, h]

/-- **The integral of the cubic form does not change under homotopies** that are constant far
away. -/
theorem integral_cubic_eq {g : ℝ → V → A} (hT : ∀ x y, T (x * y) = T (y * x))
    (hg : ContDiff ℝ ∞ fun q : ℝ × V => g q.1 q.2) (hu : ∀ t x, IsUnit (g t x))
    (h1 : ∀ t x, R < ‖x‖ → g t x = 1) (x y z : V) (a b : ℝ) :
    ∫ p, cubic T (g b) x y z p ∂μ = ∫ p, cubic T (g a) x y z p ∂μ := by
  have h := integral_cubic_slice_eq μ hT hg (fun q => hu q.1 q.2) h1 x y z a b
  simpa only [cubic_slice hg] using h

end Integral

end Published2.FramingAtInfinity
