import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Levi form and a smooth maximum

A real function on a complex vector space whose Levi form is positive along the tangent spaces of a
complex submanifold is a potential of a symplectic form on it.  The larger one of two such functions
can be smoothed where they are nearly equal.

## Main definitions and results

* `SeidelSmith.levi`: the Levi form.
* `SeidelSmith.softMax`: the smooth maximum; it is `u` where `v ≤ u` and `v` up to a constant where
  `u + 1 ≤ v`.
* `SeidelSmith.levi_softMax_pos`.
-/

open Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Levi form of a function on a complex vector space: the sum of its second derivatives along
`v` and `i v`. -/
def levi (Φ : E → ℝ) (y v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ Φ) y v v + fderiv ℝ (fderiv ℝ Φ) y (Complex.I • v) (Complex.I • v)

variable {Φ Ψ u w : E → ℝ} {y v : E}

theorem levi_congr (h : Φ =ᶠ[𝓝 y] Ψ) : levi Φ y v = levi Ψ y v := by
  rw [levi, levi, h.fderiv.fderiv_eq]

theorem levi_add (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w) :
    levi (fun x => u x + w x) y v = levi u y v + levi w y v := by
  have d1 : ∀ {f : E → ℝ}, ContDiff ℝ 2 f → Differentiable ℝ f := fun h =>
    h.differentiable (by simp)
  have d2 : ∀ {f : E → ℝ}, ContDiff ℝ 2 f → Differentiable ℝ (fderiv ℝ f) := fun h =>
    (h.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have e : fderiv ℝ (fun x => u x + w x) = fun x => fderiv ℝ u x + fderiv ℝ w x :=
    funext fun x => fderiv_add (d1 hu x) (d1 hw x)
  rw [levi, e, fderiv_fun_add (d2 hu y) (d2 hw y)]
  simp only [levi, add_apply]
  ring

theorem levi_const_mul (hu : ContDiff ℝ 2 u) (c : ℝ) :
    levi (fun x => c * u x) y v = c * levi u y v := by
  have e : fderiv ℝ (fun x => c * u x) = fun x => c • fderiv ℝ u x :=
    funext fun x => fderiv_const_mul (hu.differentiable (by simp) x) c
  rw [levi, e, fderiv_fun_const_smul
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) y)]
  simp only [levi, smul_apply, smul_eq_mul]
  ring

theorem levi_sub_const (c : ℝ) : levi (fun x => u x - c) y v = levi u y v := by
  have e : fderiv ℝ (fun x => u x - c) = fderiv ℝ u := funext fun x => fderiv_sub_const c
  rw [levi, levi, e]

/-- The Levi form after a holomorphic map. -/
theorem levi_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {Φ : V → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) {f : E → V} (hf : ContDiff ℝ 2 f) (hd : Differentiable ℂ f) {y v : E} :
    levi (fun x => Φ (f x)) y v = levi Φ (f y) (fderiv ℂ f y v) := by
  have hI : ∀ x w, fderiv ℝ f x (Complex.I • w) = Complex.I • fderiv ℝ f x w := fun x w => by
    rw [(hd x).fderiv_restrictScalars ℝ]
    exact (fderiv ℂ f x).map_smul _ _
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) y
  -- the second derivatives of a holomorphic map along `v` and `i v` cancel
  have hI' : ∀ w u, fderiv ℝ (fderiv ℝ f) y w (Complex.I • u) =
      Complex.I • fderiv ℝ (fderiv ℝ f) y w u := fun w u => by
    have h1 := (hf'.hasFDerivAt.clm_apply (hasFDerivAt_const (Complex.I • u) y)).unique
      (((hf'.hasFDerivAt.clm_apply (hasFDerivAt_const u y)).const_smul
        Complex.I).congr_of_eventuallyEq (Eventually.of_forall fun x => hI x u))
    simpa using DFunLike.congr_fun h1 w
  have hs : IsSymmSndFDerivAt ℝ f y := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have h0 : fderiv ℝ (fderiv ℝ f) y (Complex.I • v) (Complex.I • v) =
      -fderiv ℝ (fderiv ℝ f) y v v := by
    rw [hI', hs.eq, hI', smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  have h1 : fderiv ℝ (fun x => Φ (f x)) = fun x => (fderiv ℝ Φ (f x)).comp (fderiv ℝ f x) :=
    funext fun x => ((hΦ.differentiable (by simp) (f x)).hasFDerivAt.comp x
      (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  have h2 := ((((hΦ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
    (f y)).hasFDerivAt.comp y (hf.differentiable (by simp) y).hasFDerivAt).clm_comp
      hf'.hasFDerivAt).fderiv
  have h3 : ∀ w, fderiv ℝ (fun x => (fderiv ℝ Φ (f x)).comp (fderiv ℝ f x)) y w w =
      fderiv ℝ Φ (f y) (fderiv ℝ (fderiv ℝ f) y w w) +
        fderiv ℝ (fderiv ℝ Φ) (f y) (fderiv ℝ f y w) (fderiv ℝ f y w) := fun w =>
    congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L w w) h2
  have h4 : fderiv ℂ f y v = fderiv ℝ f y v := by
    rw [(hd y).fderiv_restrictScalars ℝ]
    rfl
  rw [levi, h1, h3, h3, h0, hI, map_neg, h4, levi]
  ring

/-- The Levi form of the square of the norm. -/
theorem levi_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {y v : E} :
    levi (fun x : E => ‖x‖ ^ 2) y v = 4 * ‖v‖ ^ 2 := by
  let := InnerProductSpace.complexToReal (G := E)
  let R : E →L[ℝ] E →L[ℝ] ℝ := (2 : ℝ) • (ContinuousLinearMap.compL ℝ E ℂ ℝ Complex.reCLM).comp
    (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := E)).toContinuousLinearMap
  have hR : ∀ x w, R x w = 2 * (inner ℂ x w).re := fun x w => rfl
  have e : fderiv ℝ (fun x : E => ‖x‖ ^ 2) = R := by
    funext x
    ext w
    rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv, hR]
    simp [real_inner_eq_re_inner ℂ]
  rw [levi, e, R.fderiv, hR, hR, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq,
    inner_self_eq_norm_sq, norm_smul, Complex.norm_I, one_mul]
  ring

/-- A convex increasing function, zero for negative numbers and of slope one after `1`. -/
def ramp (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition s

theorem hasDerivAt_ramp (t : ℝ) : HasDerivAt ramp (Real.smoothTransition t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.stronglyMeasurableAtFilter _ _)
    Real.smoothTransition.continuous.continuousAt

theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  contDiff_infty_iff_deriv.2 ⟨fun t => (hasDerivAt_ramp t).differentiableAt, by
    rw [funext fun t => (hasDerivAt_ramp t).deriv]
    exact Real.smoothTransition.contDiff⟩

theorem ramp_of_nonpos {t : ℝ} (h : t ≤ 0) : ramp t = 0 := by
  rw [ramp, intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_,
    intervalIntegral.integral_zero]
  rw [uIcc_of_ge h] at hs
  exact Real.smoothTransition.zero_of_nonpos hs.2

theorem ramp_of_one_le {t : ℝ} (h : 1 ≤ t) : ramp t = ramp 1 + (t - 1) := by
  have hi := Real.smoothTransition.continuous.intervalIntegrable (μ := MeasureTheory.volume)
  rw [ramp, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 t),
    intervalIntegral.integral_congr (a := 1) (b := t) (g := fun _ => 1) fun s hs => ?_]
  · simp [ramp]
  · rw [uIcc_of_le h] at hs
    exact Real.smoothTransition.one_of_one_le hs.1

theorem ramp_le {t : ℝ} : ramp t ≤ max t 0 := by
  rcases le_total t 0 with h | h
  · rw [ramp_of_nonpos h]
    exact le_max_right _ _
  · refine le_max_of_le_left ?_
    calc ramp t ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) := intervalIntegral.integral_mono_on h
          (Real.smoothTransition.continuous.intervalIntegrable _ _) (by simp)
          fun s _ => Real.smoothTransition.le_one s
      _ = t := by simp

/-- Second derivatives of a function composed with the ramp. -/
theorem levi_ramp (hw : ContDiff ℝ 2 w) : levi (fun x => ramp (w x)) y v =
    deriv Real.smoothTransition (w y) *
      (fderiv ℝ w y v ^ 2 + fderiv ℝ w y (Complex.I • v) ^ 2) +
    Real.smoothTransition (w y) * levi w y v := by
  have d1 := hw.differentiable (by simp)
  have d2 : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have e : fderiv ℝ (fun x => ramp (w x)) =
      fun x => Real.smoothTransition (w x) • fderiv ℝ w x :=
    funext fun x => ((hasDerivAt_ramp (w x)).comp_hasFDerivAt x (d1 x).hasFDerivAt).fderiv
  have h1 : HasFDerivAt (fun x => Real.smoothTransition (w x))
      (deriv Real.smoothTransition (w y) • fderiv ℝ w y) y :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (w y)).hasDerivAt.comp_hasFDerivAt y (d1 y).hasFDerivAt
  have h2 : HasFDerivAt (fun x => Real.smoothTransition (w x) • fderiv ℝ w x) _ y :=
    h1.smul (d2 y).hasFDerivAt
  rw [levi, e, h2.fderiv]
  simp only [levi, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- The smooth maximum of two functions. -/
def softMax {X : Type*} (u w : X → ℝ) (x : X) : ℝ :=
  u x + ramp (w x - u x)

section SoftMax

variable {X : Type*} {u w : X → ℝ} {x : X}

theorem softMax_le : softMax u w x ≤ max (u x) (w x) := by
  have h := ramp_le (t := w x - u x)
  rw [softMax]
  rcases le_total (w x - u x) 0 with h' | h'
  · rw [max_eq_right h'] at h
    exact le_max_of_le_left (by linarith)
  · rw [max_eq_left h'] at h
    exact le_max_of_le_right (by linarith)

variable [TopologicalSpace X]

theorem softMax_eventuallyEq_left (hu : Continuous u) (hw : Continuous w) (h : w x < u x) :
    softMax u w =ᶠ[𝓝 x] u :=
  (hw.continuousAt.eventually_lt hu.continuousAt h).mono fun z hz => by
    rw [softMax, ramp_of_nonpos (sub_nonpos.2 hz.le), add_zero]

theorem softMax_eventuallyEq_right (hu : Continuous u) (hw : Continuous w) (h : u x + 1 < w x) :
    softMax u w =ᶠ[𝓝 x] fun z => w z - (1 - ramp 1) :=
  ((hu.continuousAt.add continuousAt_const).eventually_lt hw.continuousAt h).mono fun z hz => by
    have hz' : u z + 1 < w z := hz
    rw [softMax, ramp_of_one_le (by linarith)]
    ring

end SoftMax

/-- The smooth maximum has a positive Levi form where both functions have one; of a function that is
much smaller than the other nothing is needed. -/
theorem levi_softMax_pos (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w)
    (h : w y < u y + 1 → 0 < levi u y v) (h' : u y < w y → 0 < levi w y v) :
    0 < levi (softMax u w) y v := by
  have hd : ContDiff ℝ 2 fun x => w x - u x := hw.sub hu
  have e : levi w y v = levi (fun x => w x - u x) y v + levi u y v := by
    rw [← levi_add hd hu]
    exact congrArg (levi · y v) (funext fun x => (sub_add_cancel (w x) (u x)).symm)
  have e' : levi (softMax u w) y v = levi u y v + levi (fun x => ramp (w x - u x)) y v :=
    levi_add hu ((contDiff_infty.1 contDiff_ramp 2).comp hd)
  have s0 := Real.smoothTransition.nonneg (w y - u y)
  have s1 := Real.smoothTransition.le_one (w y - u y)
  have s2 : 0 ≤ deriv Real.smoothTransition (w y - u y) *
      (fderiv ℝ (fun x => w x - u x) y v ^ 2 +
        fderiv ℝ (fun x => w x - u x) y (Complex.I • v) ^ 2) :=
    mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity)
  rw [e', levi_ramp hd]
  rcases le_or_gt (w y) (u y) with h1 | h1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    linarith [h (by linarith)]
  rcases lt_or_ge (w y) (u y + 1) with h2 | h2
  · have := convex_Ioi (𝕜 := ℝ) (0 : ℝ) (h h2) (h' h1) (sub_nonneg.2 s1) s0 (sub_add_cancel _ _)
    simp only [mem_Ioi, smul_eq_mul] at this
    nlinarith
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    linarith [h' h1]

end SeidelSmith
