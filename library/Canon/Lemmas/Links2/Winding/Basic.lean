import Canon.Lemmas.Analysis.LogIntegral
import Canon.Lemmas.Links2.Winding.Lift
import Canon.Published2.Winding.Basic
import Mathlib.Analysis.Complex.Convex

/-!
# Rules for changes of angle and winding numbers

The change of angle, the change of a logarithm and the winding number of a path may be read off any
continuous choice of the angle or of the logarithm. A segment is seen from a point under the
argument of the quotient of the two directions.
-/

open scoped unitInterval Real

namespace Published2.Winding

/-- The change of angle may be read off every continuous choice of the angle. -/
theorem angleChange_eq_sub {γ : C(I, Circle)} {θ : I → ℝ} (hθ : Continuous θ)
    (h : ∀ t, Circle.exp (θ t) = γ t) : angleChange γ = θ 1 - θ 0 := by
  rw [angleChange, circle_liftPath_one hθ h]
  ring

/-- Every path in the circle has a continuous angle. -/
theorem exists_angle (γ : C(I, Circle)) : ∃ θ : C(I, ℝ), ∀ t, Circle.exp (θ t) = γ t :=
  ⟨Circle.isCoveringMap_exp.liftPath γ (Complex.arg (γ 0)) (Circle.exp_arg _).symm,
    fun t => congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ _ _) t⟩

/-- The change of the logarithm may be read off every continuous logarithm. -/
theorem logChange_eq_sub {γ : C(I, {z : ℂ // z ≠ 0})} {l : I → ℂ} (hl : Continuous l)
    (h : ∀ t, Complex.exp (l t) = γ t) : logChange γ = l 1 - l 0 := by
  rw [logChange, complex_liftPath_one hl h]
  ring

/-- Every path in the plane that misses the origin has a continuous logarithm. -/
theorem exists_log (γ : C(I, {z : ℂ // z ≠ 0})) : ∃ l : C(I, ℂ), ∀ t, Complex.exp (l t) = γ t :=
  ⟨Complex.isCoveringMap_exp.liftPath γ (Complex.log (γ 0))
      (Subtype.ext (Complex.exp_log (γ 0).2).symm),
    fun t => congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts γ _ _) t)⟩

/-- The winding number may be read off every continuous logarithm of the vector from the point to
the path. -/
theorem windingNumber_eq_of_exp {q : ℂ} {γ : C(I, {z : ℂ // z ≠ q})} {l : I → ℂ} (hl : Continuous l)
    (h : ∀ t, Complex.exp (l t) = γ t - q) :
    windingNumber q γ = (l 1 - l 0).im / (2 * π) := by
  rw [windingNumber, logChange_eq_sub hl h]

/-- The winding number may be read off every continuous angle of polar coordinates about the
point. -/
theorem windingNumber_eq_of_polar {q : ℂ} {γ : C(I, {z : ℂ // z ≠ q})} {θ : I → ℝ}
    (hθ : Continuous θ) (h : ∀ t, (γ t : ℂ) - q = ‖(γ t : ℂ) - q‖ * Complex.exp (θ t * Complex.I)) :
    windingNumber q γ = (θ 1 - θ 0) / (2 * π) := by
  have hne : ∀ t, ‖(γ t : ℂ) - q‖ ≠ 0 := fun t => norm_ne_zero_iff.2 (sub_ne_zero.2 (γ t).2)
  have hc : Continuous fun t => Real.log ‖(γ t : ℂ) - q‖ := Continuous.log (by fun_prop) hne
  rw [windingNumber_eq_of_exp (l := fun t => Real.log ‖(γ t : ℂ) - q‖ + θ t * Complex.I)
    (by fun_prop) fun t => ?_]
  · simp
  · rw [Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.2 (sub_ne_zero.2 (γ t).2))]
    exact (h t).symm

/-- Every path in the plane that misses a point has a continuous angle about it. -/
theorem exists_polar {q : ℂ} (γ : C(I, {z : ℂ // z ≠ q})) : ∃ θ : C(I, ℝ),
    ∀ t, (γ t : ℂ) - q = ‖(γ t : ℂ) - q‖ * Complex.exp (θ t * Complex.I) := by
  obtain ⟨l, hl⟩ := exists_log ⟨fun t => ⟨γ t - q, sub_ne_zero.2 (γ t).2⟩, by fun_prop⟩
  refine ⟨⟨fun t => (l t).im, by fun_prop⟩, fun t => ?_⟩
  have h : Complex.exp (l t) = γ t - q := hl t
  change (γ t : ℂ) - q = ‖(γ t : ℂ) - q‖ * Complex.exp ((l t).im * Complex.I)
  rw [← h, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

/-- The change of the logarithm along a path in the unit circle is `i` times the change of angle. -/
theorem logChange_circle (γ : C(I, Circle)) :
    logChange ⟨fun t => ⟨γ t, (γ t).coe_ne_zero⟩, by fun_prop⟩ = angleChange γ * Complex.I := by
  obtain ⟨θ, hθ⟩ := exists_angle γ
  rw [angleChange_eq_sub θ.continuous hθ, logChange_eq_sub (l := fun t => θ t * Complex.I)
    (by fun_prop) fun t => ?_]
  · push_cast; ring
  · simp [← hθ, Circle.coe_exp]

/-- A continuous family of paths in the plane that miss the origin has a continuous family of
logarithms. -/
theorem exists_log_homotopy (H : C(I × I, {z : ℂ // z ≠ 0})) :
    ∃ L : C(I × I, ℂ), ∀ p, Complex.exp (L p) = H p := by
  obtain ⟨l, hl⟩ := exists_log (H.comp ⟨fun t => (0, t), by fun_prop⟩)
  have h₀ : ∀ t, H (0, t) = ⟨Complex.exp (l t), Complex.exp_ne_zero _⟩ := fun t =>
    Subtype.ext (hl t).symm
  exact ⟨Complex.isCoveringMap_exp.liftHomotopy H l h₀, fun p =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H l h₀) p)⟩

/-- Along a continuously differentiable arc that misses `q` the integral of `dz / (z - q)` gives a
continuous logarithm of `z - q`. -/
theorem exists_log_integral {q : ℂ} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hq : ∀ t ∈ I, f t ≠ q) :
    ∃ l : C(I, ℂ), (∀ t : I, Complex.exp (l t) = f t - q) ∧
      l 1 - l 0 = ∫ t in (0 : ℝ)..1, deriv f t / (f t - q) := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hmem (t : I) : ∀ s ∈ Set.uIcc (0 : ℝ) t, f s ≠ q := fun s hs => by
    rw [Set.uIcc_of_le t.2.1] at hs
    exact hq s ⟨hs.1, hs.2.trans t.2.2⟩
  let l : C(I, ℂ) := ⟨fun t => Complex.log (f 0 - q) + ∫ s in (0 : ℝ)..t, deriv f s / (f s - q),
    continuous_const.add (continuous_iff_continuousAt.2 fun t =>
      (LogIntegral.hasDerivAt_integral hf.continuous hf' (hmem t)).continuousAt.comp
        continuous_subtype_val.continuousAt)⟩
  refine ⟨l, fun t => ?_, by simp [l]⟩
  rw [ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_log (sub_ne_zero.2 (hq 0 (by simp))),
    mul_comm]
  exact LogIntegral.exp_integral_mul (fun s => (hf.differentiable one_ne_zero s).hasDerivAt) hf'
    (hmem t)

/-- Along a continuously differentiable arc that misses the origin the change of the logarithm is
the integral of `dz / z`. -/
theorem logChange_eq_integral {γ : C(I, {z : ℂ // z ≠ 0})} {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (h : ∀ t : I, (γ t : ℂ) = f t) : logChange γ = ∫ t in (0 : ℝ)..1, deriv f t / f t := by
  obtain ⟨l, hl, h1⟩ := exists_log_integral (q := 0) hf fun t ht => (h ⟨t, ht⟩).symm.trans_ne
    (γ ⟨t, ht⟩).2
  simp only [sub_zero] at hl h1
  rw [logChange_eq_sub l.continuous fun t => (hl t).trans (h t).symm, h1]

/-- The winding number of a continuously differentiable arc is the imaginary part of the integral of
`dz / (z - q)`, divided by `2π`. -/
theorem windingNumber_eq_integral {q : ℂ} {γ : C(I, {z : ℂ // z ≠ q})} {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (h : ∀ t : I, (γ t : ℂ) = f t) :
    windingNumber q γ = (∫ t in (0 : ℝ)..1, deriv f t / (f t - q)).im / (2 * π) := by
  obtain ⟨l, hl, h1⟩ := exists_log_integral (q := q) hf fun t ht => (h ⟨t, ht⟩).symm.trans_ne
    (γ ⟨t, ht⟩).2
  rw [windingNumber_eq_of_exp l.continuous fun t => (hl t).trans (by rw [h]), h1]

/-- The winding number of a closed path is an integer. -/
theorem exists_windingNumber_eq_int {q : ℂ} {γ : C(I, {z : ℂ // z ≠ q})} (h : γ 0 = γ 1) :
    ∃ k : ℤ, windingNumber q γ = k := by
  obtain ⟨l, hl⟩ := exists_log ⟨fun t => ⟨γ t - q, sub_ne_zero.2 (γ t).2⟩, by fun_prop⟩
  have hl' : ∀ t, Complex.exp (l t) = γ t - q := hl
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (l 1) = Complex.exp (l 0) by rw [hl', hl', h])
  refine ⟨k, ?_⟩
  rw [windingNumber_eq_of_exp l.continuous hl', hk]
  have : (k : ℝ) * (2 * π) / (2 * π) = k := mul_div_cancel_right₀ _ (by positivity)
  simp [this]

/-- A segment that misses `q` is seen from `q` under the argument of the quotient of the directions
of its ends. -/
theorem windingNumber_segment {q a b : ℂ} {γ : C(I, {z : ℂ // z ≠ q})}
    (h : ∀ t : I, (γ t : ℂ) = AffineMap.lineMap a b (t : ℝ)) :
    windingNumber q γ = Complex.arg ((b - q) / (a - q)) / (2 * π) := by
  have ha : a - q ≠ 0 := sub_ne_zero.2 (by simpa [h] using (γ 0).2)
  set u : ℂ := (b - q) / (a - q) with hu
  have hline : ∀ t : I, (γ t : ℂ) - q = (a - q) * (1 + t * (u - 1)) := fun t => by
    rw [h, AffineMap.lineMap_apply, hu]
    simp only [vsub_eq_sub, vadd_eq_add, Complex.real_smul]
    field_simp
    ring
  have hu' : 1 + (u - 1) ∈ Complex.slitPlane := by
    rw [add_sub_cancel, Complex.mem_slitPlane_iff_not_le_zero]
    intro hle
    obtain ⟨r, hr⟩ : ∃ r : ℝ, u = r := ⟨u.re, Complex.ext rfl (Complex.le_def.1 hle).2⟩
    have hr₀ : r ≤ 0 := Complex.real_le_real.1 (by simpa [hr] using hle)
    have ht : (1 - r)⁻¹ ∈ I :=
      ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
    refine sub_ne_zero.2 (γ ⟨_, ht⟩).2 ?_
    have h₁ : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 - r).ne'
    rw [hline, hr]
    push_cast
    field_simp
    ring
  have hslit : ∀ t : I, 1 + (t : ℂ) * (u - 1) ∈ Complex.slitPlane := fun t => by
    simpa using StarConvex.add_smul_mem Complex.starConvex_one_slitPlane hu' t.2.1 t.2.2
  rw [windingNumber_eq_of_exp (l := fun t => Complex.log (a - q) + Complex.log (1 + t * (u - 1)))
    (continuous_const.add (Continuous.clog (by fun_prop) hslit)) fun t => ?_]
  · simp [Complex.log_im]
  · rw [hline, Complex.exp_add, Complex.exp_log ha,
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit t))]

end Published2.Winding
