/-
The multiplicities of the disks between the real axis and the punctured unit circle.
-/
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Canon.Lemmas.HeegaardFloer.Degree
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The multiplicities of the bigon

In the complex plane, seen as its own first symmetric product, take the real axis and the unit
circle without the point `-i`, which meet at `-1` and `1`.  The multiplicity of a Whitney disk
between them at a point off the two curves is the number of turns of its boundary around the
point (`HeegaardFloer.PlaneModel.hasWinding_of_hasMultiplicity`), and the boundary conditions
give this number:

* at a point of the open upper half of the unit disc, the region between the two curves, it is
  `1` for the disks from `-1` to `1`, `-1` for the disks from `1` to `-1` and `0` for the disks
  from a point to itself;
* at a point of the open lower half of the unit disc, or outside the closed unit disc and off
  the real axis, it is `0`.

The bigon map has these multiplicities: it takes every value of the open upper half disc once,
with a complex derivative other than zero, and takes no value of the other regions.
-/

noncomputable section

open Set Metric Complex

open scoped Real ComplexConjugate Manifold

namespace HeegaardFloer

namespace ModelDisk

/-! ### The winding of the boundary of a bigon around a point -/

/-- The exponential of `i` times the sum of the arguments of two non-zero complex numbers is
their product divided by its modulus. -/
theorem exp_arg_add_arg_mul_I {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    Complex.exp (((arg u + arg v : ℝ) : ℂ) * I) = u * v / ‖u * v‖ := by
  push_cast
  rw [add_mul, Complex.exp_add, exp_arg_mul_I hu, exp_arg_mul_I hv, norm_mul]
  push_cast
  rw [div_mul_div_comm]

/-- Let `f` be real on the arc of the unit circle of non-negative real part and of modulus one
on the arc of non-positive real part.  Around a point outside the closed unit disc and off the
real axis, `f` does not wind: the quotient of `f` by the point stays in the real axis on the
first arc and in the open unit disc on the second. -/
theorem hasWinding_sub_of_one_lt_norm {f : ℂ → ℂ} (hc : ContinuousOn f (sphere 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖f z‖ = 1) {w₀ : ℂ} (hw : 1 < ‖w₀‖)
    (him : w₀.im ≠ 0) : HasWinding (fun z => f z - w₀) 0 := by
  have hw0 : w₀ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hw)
  have hmem : ∀ t : ℝ, Complex.exp (t * I) ∈ sphere (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hfc : Continuous fun t : ℝ => f (Complex.exp (t * I)) :=
    hc.comp_continuous (by fun_prop) hmem
  have hargc : ContinuousOn arg slitPlane := fun z hz =>
    (Complex.continuousAt_arg hz).continuousWithinAt
  have hslit : ∀ t : ℝ, 1 - f (Complex.exp (t * I)) / w₀ ∈ slitPlane := by
    intro t
    rcases le_total 0 (Complex.exp (t * I)).re with h | h
    · have h0 := hα _ (Complex.norm_exp_ofReal_mul_I t) h
      rw [Complex.mem_slitPlane_iff]
      by_cases hf : (f (Complex.exp (t * I))).re = 0
      · left
        have : f (Complex.exp (t * I)) = 0 := Complex.ext hf h0
        rw [this]
        simp
      · right
        rw [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero, Complex.div_im, h0, zero_mul,
          zero_div, zero_sub, neg_ne_zero]
        exact div_ne_zero (mul_ne_zero hf him) (Complex.normSq_pos.2 hw0).ne'
    · have h1 := hβ _ (Complex.norm_exp_ofReal_mul_I t) h
      have h2 : ‖-(f (Complex.exp (t * I)) / w₀)‖ < 1 := by
        rw [norm_neg, norm_div, h1, div_lt_one (zero_lt_one.trans hw)]
        exact hw
      simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one h2
  have hϑ : Continuous fun t : ℝ => arg (-w₀) + arg (1 - f (Complex.exp (t * I)) / w₀) :=
    continuous_const.add (hargc.comp_continuous (continuous_const.sub (hfc.div_const _)) hslit)
  have hexp : ∀ t : ℝ, Complex.exp (((arg (-w₀) + arg (1 - f (Complex.exp (t * I)) / w₀) : ℝ) : ℂ)
      * I) = (f (Complex.exp (t * I)) - w₀) / ‖f (Complex.exp (t * I)) - w₀‖ := by
    intro t
    rw [exp_arg_add_arg_mul_I (neg_ne_zero.2 hw0) (slitPlane_ne_zero (hslit t))]
    have : -w₀ * (1 - f (Complex.exp (t * I)) / w₀) = f (Complex.exp (t * I)) - w₀ := by
      field_simp
      ring
    rw [this]
  refine ⟨_, _, hϑ.continuousOn, hϑ.continuousOn, fun t _ => hexp t, fun t _ => hexp t, ?_⟩
  simp only [exp_pi_div_two_mul_I', exp_neg_pi_div_two_mul_I, exp_three_pi_div_two_mul_I]
  push_cast
  ring

/-- Let `f` be real on the arc of the unit circle of non-negative real part, and of modulus one
and different from `-i` on the arc of non-positive real part.  Around a point `w₀` of the open
unit disc off the real axis, the number of turns of `f` is read off from the values of `f` at
`-i` and `i`: on the first arc `f - w₀` stays in a half plane, and on the second arc it is `f`
times a number of positive real part, while `-i f` stays off the negative real axis. -/
theorem hasWinding_sub_of_norm_lt_one {f : ℂ → ℂ} (hc : ContinuousOn f (sphere 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖f z‖ = 1 ∧ f z ≠ -I)
    {w₀ : ℂ} (hw : ‖w₀‖ < 1) (him : w₀.im ≠ 0) {n : ℤ}
    (hn : (arg (f I - w₀) - arg (-I * f I) - arg (1 - w₀ / f I)) -
      (arg (f (-I) - w₀) - arg (-I * f (-I)) - arg (1 - w₀ / f (-I))) = 2 * π * n) :
    HasWinding (fun z => f z - w₀) n := by
  have hmem : ∀ t : ℝ, Complex.exp (t * I) ∈ sphere (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hfc : Continuous fun t : ℝ => f (Complex.exp (t * I)) :=
    hc.comp_continuous (by fun_prop) hmem
  have hargc : ContinuousOn arg slitPlane := fun z hz =>
    (Complex.continuousAt_arg hz).continuousWithinAt
  have hαt : ∀ t ∈ Icc (-(π / 2)) (π / 2), (f (Complex.exp (t * I))).im = 0 := fun t ht =>
    hα _ (Complex.norm_exp_ofReal_mul_I t) (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht)
  have hβt : ∀ t ∈ Icc (π / 2) (3 * π / 2),
      ‖f (Complex.exp (t * I))‖ = 1 ∧ f (Complex.exp (t * I)) ≠ -I := fun t ht =>
    hβ _ (Complex.norm_exp_ofReal_mul_I t) (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
  have hslit₁ : ∀ t ∈ Icc (-(π / 2)) (π / 2), f (Complex.exp (t * I)) - w₀ ∈ slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff]
    right
    rw [Complex.sub_im, hαt t ht, zero_sub, neg_ne_zero]
    exact him
  have hslit₂ : ∀ t ∈ Icc (π / 2) (3 * π / 2), -I * f (Complex.exp (t * I)) ∈ slitPlane := by
    intro t ht
    obtain ⟨h1, h2⟩ := hβt t ht
    refine mem_slitPlane_of_norm_eq_one (by rw [norm_mul, norm_neg, norm_I, one_mul, h1])
      fun h => h2 ?_
    have h3 : f (Complex.exp (t * I)) = I * (-I * f (Complex.exp (t * I))) := by
      rw [← mul_assoc]
      simp
    rw [h3, h]
    simp
  have hslit₃ : ∀ t ∈ Icc (π / 2) (3 * π / 2),
      1 - w₀ / f (Complex.exp (t * I)) ∈ slitPlane := by
    intro t ht
    obtain ⟨h1, -⟩ := hβt t ht
    have h2 : ‖-(w₀ / f (Complex.exp (t * I)))‖ < 1 := by
      rw [norm_neg, norm_div, h1, div_one]
      exact hw
    simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one h2
  refine ⟨fun t => arg (f (Complex.exp (t * I)) - w₀),
    fun t => arg (-I * f (Complex.exp (t * I))) + π / 2 +
      arg (1 - w₀ / f (Complex.exp (t * I))), ?_, ?_, ?_, ?_, ?_⟩
  · exact hargc.comp (hfc.sub continuous_const).continuousOn hslit₁
  · refine ((hargc.comp (continuous_const.mul hfc).continuousOn hslit₂).add
      continuousOn_const).add (hargc.comp ?_ hslit₃)
    refine continuousOn_const.sub (continuousOn_const.div hfc.continuousOn fun t ht => ?_)
    exact norm_ne_zero_iff.1 (by rw [(hβt t ht).1]; exact one_ne_zero)
  · intro t ht
    exact exp_arg_mul_I (slitPlane_ne_zero (hslit₁ t ht))
  · intro t ht
    obtain ⟨h1, -⟩ := hβt t ht
    have hf0 : f (Complex.exp (t * I)) ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
    have hu := slitPlane_ne_zero (hslit₂ t ht)
    have hS := slitPlane_ne_zero (hslit₃ t ht)
    have hfac : f (Complex.exp (t * I)) - w₀ =
        f (Complex.exp (t * I)) * (1 - w₀ / f (Complex.exp (t * I))) := by
      field_simp
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, exp_arg_mul_I hu, exp_arg_mul_I hS,
      Complex.exp_pi_div_two_mul_I, hfac, norm_mul, norm_mul, norm_neg, norm_I, h1]
    simp only [one_mul, ofReal_one, div_one]
    have hI : -I * f (Complex.exp (t * I)) * I = f (Complex.exp (t * I)) := by
      linear_combination (-(f (Complex.exp (t * I)))) * I_mul_I
    rw [hI, mul_div_assoc]
  · simp only [exp_pi_div_two_mul_I', exp_neg_pi_div_two_mul_I, exp_three_pi_div_two_mul_I]
    linarith

/-- A real number of modulus one is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_im_eq_zero {v : ℂ} (h1 : v.im = 0) (h2 : ‖v‖ = 1) :
    v = 1 ∨ v = -1 := by
  have h3 : (v.re - 1) * (v.re + 1) = 0 := by
    have := Complex.sq_norm v
    rw [h2, Complex.normSq_apply, h1] at this
    nlinarith
  rcases mul_eq_zero.1 h3 with h | h
  · exact Or.inl (Complex.ext (by simp; linarith) (by simp [h1]))
  · exact Or.inr (Complex.ext (by simp; linarith) (by simp [h1]))

/-- The angle that enters the number of turns around `w₀`, at the corner `1`. -/
theorem arg_sub_sub_arg_one (w₀ : ℂ) :
    arg (1 - w₀) - arg (-I * 1) - arg (1 - w₀ / 1) = π / 2 := by
  rw [mul_one, div_one, Complex.arg_neg_I]
  ring

/-- The angle that enters the number of turns around `w₀`, at the corner `-1`, for `w₀` in the
upper half plane. -/
theorem arg_sub_sub_arg_neg_one_of_im_pos {w₀ : ℂ} (him : 0 < w₀.im) :
    arg (-1 - w₀) - arg (-I * -1) - arg (1 - w₀ / -1) = -(3 * π / 2) := by
  have e1 : -I * (-1 : ℂ) = I := by ring
  have e2 : (1 : ℂ) - w₀ / -1 = 1 + w₀ := by ring
  have e3 : (-1 : ℂ) - w₀ = -(1 + w₀) := by ring
  rw [e1, e2, e3, Complex.arg_I, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using him)]
  ring

/-- The angle that enters the number of turns around `w₀`, at the corner `-1`, for `w₀` in the
lower half plane. -/
theorem arg_sub_sub_arg_neg_one_of_im_neg {w₀ : ℂ} (him : w₀.im < 0) :
    arg (-1 - w₀) - arg (-I * -1) - arg (1 - w₀ / -1) = π / 2 := by
  have e1 : -I * (-1 : ℂ) = I := by ring
  have e2 : (1 : ℂ) - w₀ / -1 = 1 + w₀ := by ring
  have e3 : (-1 : ℂ) - w₀ = -(1 + w₀) := by ring
  rw [e1, e2, e3, Complex.arg_I, Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using him)]
  ring

/-- Let `f` be real on the arc of the unit circle of non-negative real part, and of modulus one
and different from `-i` on the arc of non-positive real part, so that `f (-i)` and `f i` are
`1` or `-1`.  Around a point of the open upper half of the unit disc `f` winds
`(f i - f (-i)) / 2` times: once when it runs from `-1` to `1`, minus once when it runs from `1`
to `-1`, and not at all when it returns to its starting point. -/
theorem hasWinding_sub_of_im_pos {f : ℂ → ℂ} (hc : ContinuousOn f (sphere 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖f z‖ = 1 ∧ f z ≠ -I)
    {w₀ : ℂ} (hw : ‖w₀‖ < 1) (him : 0 < w₀.im) {n : ℤ} (hn : f I - f (-I) = 2 * n) :
    HasWinding (fun z => f z - w₀) n := by
  have hI : ‖(I : ℂ)‖ = 1 := by simp
  have hnI : ‖(-I : ℂ)‖ = 1 := by simp
  refine hasWinding_sub_of_norm_lt_one hc hα hβ hw him.ne' ?_
  rcases eq_one_or_eq_neg_one_of_im_eq_zero (hα I hI (by simp)) (hβ I hI (by simp)).1 with
    h1 | h1 <;>
  rcases eq_one_or_eq_neg_one_of_im_eq_zero (hα (-I) hnI (by simp)) (hβ (-I) hnI (by simp)).1
    with h2 | h2 <;>
  rw [h1, h2] at hn ⊢ <;>
  simp only [arg_sub_sub_arg_one, arg_sub_sub_arg_neg_one_of_im_pos him]
  · have : n = 0 := by
      have h3 : (2 : ℂ) * n = 2 * (0 : ℤ) := by rw [← hn]; push_cast; ring
      exact_mod_cast mul_left_cancel₀ two_ne_zero h3
    rw [this]
    push_cast
    ring
  · have : n = 1 := by
      have h3 : (2 : ℂ) * n = 2 * (1 : ℤ) := by rw [← hn]; push_cast; ring
      exact_mod_cast mul_left_cancel₀ two_ne_zero h3
    rw [this]
    push_cast
    ring
  · have : n = -1 := by
      have h3 : (2 : ℂ) * n = 2 * (-1 : ℤ) := by rw [← hn]; push_cast; ring
      exact_mod_cast mul_left_cancel₀ two_ne_zero h3
    rw [this]
    push_cast
    ring
  · have : n = 0 := by
      have h3 : (2 : ℂ) * n = 2 * (0 : ℤ) := by rw [← hn]; push_cast; ring
      exact_mod_cast mul_left_cancel₀ two_ne_zero h3
    rw [this]
    push_cast
    ring

/-- Let `f` be real on the arc of the unit circle of non-negative real part, and of modulus one
and different from `-i` on the arc of non-positive real part.  Then `f` does not wind around
the points of the open lower half of the unit disc. -/
theorem hasWinding_sub_of_im_neg {f : ℂ → ℂ} (hc : ContinuousOn f (sphere 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = 0)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖f z‖ = 1 ∧ f z ≠ -I)
    {w₀ : ℂ} (hw : ‖w₀‖ < 1) (him : w₀.im < 0) : HasWinding (fun z => f z - w₀) 0 := by
  have hI : ‖(I : ℂ)‖ = 1 := by simp
  have hnI : ‖(-I : ℂ)‖ = 1 := by simp
  refine hasWinding_sub_of_norm_lt_one hc hα hβ hw him.ne ?_
  rcases eq_one_or_eq_neg_one_of_im_eq_zero (hα I hI (by simp)) (hβ I hI (by simp)).1 with
    h1 | h1 <;>
  rcases eq_one_or_eq_neg_one_of_im_eq_zero (hα (-I) hnI (by simp)) (hβ (-I) hnI (by simp)).1
    with h2 | h2 <;>
  rw [h1, h2] <;>
  simp only [arg_sub_sub_arg_one, arg_sub_sub_arg_neg_one_of_im_neg him] <;>
  push_cast <;> ring

/-! ### The derivative of the bigon map -/

/-- The derivative of the bigon map does not vanish in the open unit disc: the map has a
holomorphic left inverse. -/
theorem deriv_bigonMap_ne_zero {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) : deriv bigonMap z₀ ≠ 0 := by
  have hd : DifferentiableAt ℂ bigonMap z₀ :=
    differentiableOn_bigonMap.differentiableAt (isOpen_ball.mem_nhds (by simpa using hz₀))
  have hρ : DifferentiableAt ℂ (fun w => bigonPoly 1 w / (-I * bigonPoly (-1) w))
      (bigonMap z₀) :=
    (differentiable_bigonPoly 1).differentiableAt.div
      ((differentiableAt_const _).mul (differentiable_bigonPoly (-1)).differentiableAt)
      (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (bigonPoly_neg_one_bigonMap_ne_zero z₀))
  have hcomp := hρ.hasDerivAt.comp z₀ hd.hasDerivAt
  have hid : (fun w => bigonPoly 1 w / (-I * bigonPoly (-1) w)) ∘ bigonMap = id :=
    funext bigonPoly_div_bigonMap
  rw [hid] at hcomp
  have h1 := hcomp.unique (hasDerivAt_id z₀)
  intro h0
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

/-- The determinant of the multiplication by a complex number, as a real linear map of the
plane, is the square of its modulus. -/
theorem det_restrictScalars_toSpanSingleton (d : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).det = normSq d := by
  have h1 : clmHol ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ) = d := by
    simp only [clmHol, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    linear_combination (-d / 2) * I_mul_I
  have h2 : clmAnti ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ) = 0 := by
    simp only [clmAnti, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    linear_combination (d / 2) * I_mul_I
  rw [clm_det, h1, h2, map_zero, sub_zero]

end ModelDisk

namespace PlaneModel

/-! ### Multiplicity and winding -/

/-- The difference of the extension of a disk and a constant is continuous on the closed
disk. -/
theorem continuousOn_diskExtension_sub (u : C(closedBall (0 : ℂ) 1, ℂ)) (p : ℂ) :
    ContinuousOn (fun z => diskExtension u z - p) (closedBall 0 1) :=
  (continuousOn_diskExtension u).sub continuousOn_const

/-- The multiplicity of a disk of the plane at a point is the number of turns of its boundary
around the point. -/
theorem hasWinding_of_hasMultiplicity {u : C(closedBall (0 : ℂ) 1, ℂ)} {p : ℂ} {n : ℤ}
    (h : HasMultiplicity (fun p : Fin 1 → ℂ => p) p (planeDisk u) n) :
    ModelDisk.HasWinding (fun z => diskExtension u z - p) n := by
  obtain ⟨Z, ε, hZ, hcr, rfl⟩ := hasMultiplicity_iff.1 h
  refine ModelDisk.hasWinding_sum_of_transverse (continuousOn_diskExtension_sub u p)
    (fun z hz => ?_) fun z₀ hz₀ => ?_
  · rw [sub_eq_zero]
    exact hZ z hz
  · obtain ⟨h1, L, hL, hε, hdet⟩ := hcr z₀ hz₀
    exact ⟨h1, L, hL.sub_const p, hε, hdet⟩

/-- The multiplicity of a Whitney disk of the model at a point is the number of turns, around
the point, of the boundary of the disk of the plane. -/
theorem hasWinding_of_hasMultiplicity_eval {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)} {p : ℂ}
    {n : ℤ} (h : HasMultiplicity (fun p : Fin 1 → ℂ => p) p U n) :
    ModelDisk.HasWinding
      (fun z => diskExtension (⟨fun z => U z 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ)) z - p)
      n := by
  rw [← planeDisk_eval U] at h
  exact hasWinding_of_hasMultiplicity h

/-- The boundary conditions of a Whitney disk of the model between the real axis and the unit
circle without the point `-i`. -/
theorem boundary_of_isWhitneyDisk_eval {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)} {x y : ℂ}
    (hU : IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => x) (fun _ => y) U) :
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (diskExtension
        (⟨fun z => U z 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ)) z).im = 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → ‖diskExtension
        (⟨fun z => U z 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ)) z‖ = 1 ∧ diskExtension
        (⟨fun z => U z 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ)) z ≠ -I) ∧
      diskExtension (⟨fun z => U z 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ)) (-I) = x ∧
      diskExtension (⟨fun z => U z 0, by fun_prop⟩ : C(closedBall (0 : ℂ) 1, ℂ)) I = y := by
  rw [← planeDisk_eval U] at hU
  exact boundary_of_isWhitneyDisk (isWhitneyDisk_planeDisk_iff.1 hU)

/-- A Whitney disk from `-1` to `1` between the real axis and the unit circle without `-i` has
multiplicity one at every point of the open upper half of the unit disc at which it has a
multiplicity. -/
theorem eq_one_of_hasMultiplicity_of_im_pos {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => -1) (fun _ => 1) U) {p : ℂ}
    (hp : ‖p‖ < 1) (him : 0 < p.im) {n : ℤ}
    (h : HasMultiplicity (fun p : Fin 1 → ℂ => p) p U n) : n = 1 := by
  obtain ⟨hα, hβ, hm, hp'⟩ := boundary_of_isWhitneyDisk_eval hU
  refine (hasWinding_of_hasMultiplicity_eval h).unique (ModelDisk.hasWinding_sub_of_im_pos
    ((continuousOn_diskExtension _).mono sphere_subset_closedBall) hα hβ hp him ?_)
  rw [hm, hp']
  push_cast
  ring

/-- A Whitney disk from `1` to `-1` between the real axis and the unit circle without `-i` has
multiplicity minus one at every point of the open upper half of the unit disc at which it has a
multiplicity. -/
theorem eq_neg_one_of_hasMultiplicity_of_im_pos {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    (hU : IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => 1) (fun _ => -1) U) {p : ℂ}
    (hp : ‖p‖ < 1) (him : 0 < p.im) {n : ℤ}
    (h : HasMultiplicity (fun p : Fin 1 → ℂ => p) p U n) : n = -1 := by
  obtain ⟨hα, hβ, hm, hp'⟩ := boundary_of_isWhitneyDisk_eval hU
  refine (hasWinding_of_hasMultiplicity_eval h).unique (ModelDisk.hasWinding_sub_of_im_pos
    ((continuousOn_diskExtension _).mono sphere_subset_closedBall) hα hβ hp him ?_)
  rw [hm, hp']
  push_cast
  ring

/-- A Whitney disk from a point to itself between the real axis and the unit circle without
`-i` has multiplicity zero at every point of the open upper half of the unit disc at which it
has a multiplicity. -/
theorem eq_zero_of_hasMultiplicity_of_im_pos {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)} {x : ℂ}
    (hU : IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => x) (fun _ => x) U) {p : ℂ}
    (hp : ‖p‖ < 1) (him : 0 < p.im) {n : ℤ}
    (h : HasMultiplicity (fun p : Fin 1 → ℂ => p) p U n) : n = 0 := by
  obtain ⟨hα, hβ, hm, hp'⟩ := boundary_of_isWhitneyDisk_eval hU
  refine (hasWinding_of_hasMultiplicity_eval h).unique (ModelDisk.hasWinding_sub_of_im_pos
    ((continuousOn_diskExtension _).mono sphere_subset_closedBall) hα hβ hp him ?_)
  rw [hm, hp']
  push_cast
  ring

/-- A Whitney disk between the real axis and the unit circle without `-i` has multiplicity zero
at every point of the open lower half of the unit disc, and at every point outside the closed
unit disc and off the real axis, at which it has a multiplicity. -/
theorem eq_zero_of_hasMultiplicity_of_off {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)} {x y : ℂ}
    (hU : IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => x) (fun _ => y) U) {p : ℂ}
    (hp : ‖p‖ < 1 ∧ p.im < 0 ∨ 1 < ‖p‖ ∧ p.im ≠ 0) {n : ℤ}
    (h : HasMultiplicity (fun p : Fin 1 → ℂ => p) p U n) : n = 0 := by
  obtain ⟨hα, hβ, -, -⟩ := boundary_of_isWhitneyDisk_eval hU
  refine (hasWinding_of_hasMultiplicity_eval h).unique ?_
  rcases hp with ⟨hp, him⟩ | ⟨hp, him⟩
  · exact ModelDisk.hasWinding_sub_of_im_neg
      ((continuousOn_diskExtension _).mono sphere_subset_closedBall) hα hβ hp him
  · exact ModelDisk.hasWinding_sub_of_one_lt_norm
      ((continuousOn_diskExtension _).mono sphere_subset_closedBall) hα
      (fun z hz hre => (hβ z hz hre).1) hp him

/-! ### The multiplicities of the bigon map -/

/-- The bigon map takes every value of the open upper half of the unit disc, at a point of the
open unit disc: it winds once around the value. -/
theorem exists_bigonMap_eq {p : ℂ} (hp : ‖p‖ < 1) (him : 0 < p.im) :
    ∃ z₀ : ℂ, ‖z₀‖ < 1 ∧ bigonMap z₀ = p := by
  obtain ⟨hα, hβ, hm, hp'⟩ := boundary_of_isWhitneyDisk isWhitneyDisk_bigonDisk_punctured
  have hw : ModelDisk.HasWinding (fun z => diskExtension bigonDisk z - p) 1 :=
    ModelDisk.hasWinding_sub_of_im_pos
      ((continuousOn_diskExtension bigonDisk).mono sphere_subset_closedBall) hα hβ hp him (by
        rw [hm, hp']
        push_cast
        ring)
  by_contra hcon
  push Not at hcon
  have h0 : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension bigonDisk z - p ≠ 0 := by
    intro z hz h
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · refine hcon z hlt ?_
      rw [diskExtension_of_mem bigonDisk hz, bigonDisk_apply] at h
      exact sub_eq_zero.1 h
    · exact hw.ne_zero heq h
  have := hw.unique (ModelDisk.hasWinding_zero_of_forall_ne_zero
    (continuousOn_diskExtension_sub bigonDisk p) h0)
  omega

/-- The bigon map has multiplicity one at every point of the open upper half of the unit disc,
and no other multiplicity: it takes the value once, with a complex derivative other than
zero. -/
theorem hasMultiplicity_bigonDisk_iff_of_im_pos {p : ℂ} (hp : ‖p‖ < 1) (him : 0 < p.im)
    {n : ℤ} : HasMultiplicity (fun p : Fin 1 → ℂ => p) p (planeDisk bigonDisk) n ↔ n = 1 := by
  obtain ⟨z₀, hz₀, rfl⟩ := exists_bigonMap_eq hp him
  have hz₀' : z₀ ∈ ball (0 : ℂ) 1 := by simpa using hz₀
  have hd : HasDerivAt (diskExtension bigonDisk) (deriv bigonMap z₀) z₀ := by
    have h1 : HasDerivAt bigonMap (deriv bigonMap z₀) z₀ :=
      (differentiableOn_bigonMap.differentiableAt (isOpen_ball.mem_nhds hz₀')).hasDerivAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz₀'] with z hz
    rw [diskExtension_of_mem bigonDisk (ball_subset_closedBall hz), bigonDisk_apply]
  refine hasMultiplicity_iff_of_crossing hz₀ (fun z hz => ?_)
    (hd.hasFDerivAt.restrictScalars ℝ) (ε := 1) (Or.inl rfl) ?_
  · rw [diskExtension_of_mem bigonDisk hz, bigonDisk_apply]
    exact ⟨fun h => injective_bigonMap h, fun h => by subst h; rfl⟩
  · rw [Int.cast_one, one_mul, ModelDisk.det_restrictScalars_toSpanSingleton]
    exact normSq_pos.2 (ModelDisk.deriv_bigonMap_ne_zero hz₀)

/-- The bigon map does not take the values of the open lower half of the unit disc, nor the
values outside the closed unit disc and off the real axis: it does not wind around them. -/
theorem bigonDisk_ne {p : ℂ} (hp : ‖p‖ < 1 ∧ p.im < 0 ∨ 1 < ‖p‖ ∧ p.im ≠ 0)
    (z : closedBall (0 : ℂ) 1) : bigonDisk z ≠ p := by
  obtain ⟨hα, hβ, -, -⟩ := boundary_of_isWhitneyDisk isWhitneyDisk_bigonDisk_punctured
  have hw : ModelDisk.HasWinding (fun z => diskExtension bigonDisk z - p) 0 := by
    rcases hp with ⟨hp, him⟩ | ⟨hp, him⟩
    · exact ModelDisk.hasWinding_sub_of_im_neg
        ((continuousOn_diskExtension bigonDisk).mono sphere_subset_closedBall) hα hβ hp him
    · exact ModelDisk.hasWinding_sub_of_one_lt_norm
        ((continuousOn_diskExtension bigonDisk).mono sphere_subset_closedBall) hα
        (fun z hz hre => (hβ z hz hre).1) hp him
  have h0 : diskExtension bigonDisk z - p ≠ 0 := hw.forall_ne_zero_of_zero
    (continuousOn_diskExtension_sub bigonDisk p)
    (differentiableOn_diskExtension_bigonDisk.sub_const p) z z.2
  rw [diskExtension_of_mem bigonDisk z.2] at h0
  exact sub_ne_zero.1 h0

/-- The bigon map has multiplicity zero at every point of the open lower half of the unit disc
and at every point outside the closed unit disc and off the real axis, and no other
multiplicity. -/
theorem hasMultiplicity_bigonDisk_iff_of_off {p : ℂ}
    (hp : ‖p‖ < 1 ∧ p.im < 0 ∨ 1 < ‖p‖ ∧ p.im ≠ 0) {n : ℤ} :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) p (planeDisk bigonDisk) n ↔ n = 0 :=
  hasMultiplicity_iff_of_forall_ne (bigonDisk_ne hp)

end PlaneModel

end HeegaardFloer
