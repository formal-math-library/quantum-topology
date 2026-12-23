/-
A change of height on an interval under iterated integrals, and the flat change of height that
squashes a box into a slab.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Analysis.SmoothDivision

/-!
# Changes of height

* `Kontsevich.Closing.setIntegral_decreasing_comp`: an increasing change of variable under an
  integral over decreasing sequences in an interval.
* `Kontsevich.Closing.squash`: an increasing map of `[-1/6, 1/6]` onto `[0, h]`, flat at the
  ends, such that the square roots of the distances of its values to both ends are smooth.
* `Kontsevich.Closing.windowLevel`: the height in the window of a height in the box.
* `Kontsevich.Closing.rootParam`: the change of the square root coordinate at an inner level.
-/

open MeasureTheory Set

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Closing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- The decreasing sequences in an open interval. -/
def decreasing (d : ℕ) (a b : ℝ) : Set (Fin d → ℝ) :=
  {τ | StrictAnti τ ∧ ∀ j, τ j ∈ Ioo a b}

/-- The decreasing sequences in an open interval form a measurable set. -/
theorem measurableSet_decreasing (a b : ℝ) : MeasurableSet (decreasing d a b) := by
  have h : decreasing d a b = (⋂ i, ⋂ j, ⋂ (_ : i < j), {τ | τ j < τ i}) ∩
      ⋂ j, (fun τ : Fin d → ℝ => τ j) ⁻¹' Ioo a b := by
    ext τ
    simp [decreasing, StrictAnti]
  rw [h]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply j)
      (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ioo)

variable {φ φ' : ℝ → ℝ} {a b A B : ℝ}

/-- The derivative of a change of height, height by height. -/
def diagonal (φ' : ℝ → ℝ) (τ : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun j => φ' (τ j) • ContinuousLinearMap.proj j

/-- The determinant of the derivative of a change of height. -/
theorem det_diagonal (φ' : ℝ → ℝ) (τ : Fin d → ℝ) :
    (diagonal φ' τ).det = ∏ j, φ' (τ j) := by
  have h : ((diagonal φ' τ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
      (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = Matrix.toLin' (Matrix.diagonal fun j => φ' (τ j)) := by
    refine LinearMap.ext fun v => funext fun j => ?_
    simp [diagonal, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rw [ContinuousLinearMap.det, h, LinearMap.det_toLin', Matrix.det_diagonal]

section Comp

variable (hm : StrictMonoOn φ (Ioo a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt φ (φ' x) x)
  (himg : φ '' Ioo a b = Ioo A B)

include hd in
/-- A change of height is differentiable on the decreasing sequences. -/
theorem hasFDerivWithinAt_comp {τ : Fin d → ℝ} (hτ : τ ∈ decreasing d a b) :
    HasFDerivWithinAt (fun σ : Fin d → ℝ => fun j => φ (σ j)) (diagonal φ' τ)
      (decreasing d a b) τ :=
  (hasFDerivAt_pi.2 fun j =>
    (hd _ (hτ.2 j)).comp_hasFDerivAt τ (hasFDerivAt_apply j τ)).hasFDerivWithinAt

include hm in
/-- A change of height is injective on the decreasing sequences. -/
theorem injOn_comp :
    InjOn (fun σ : Fin d → ℝ => fun j => φ (σ j)) (decreasing d a b) := fun _ hσ _ hτ h =>
  funext fun j => hm.injOn (hσ.2 j) (hτ.2 j) (congrFun h j)

include hm himg in
/-- A change of height carries the decreasing sequences onto the decreasing sequences. -/
theorem image_comp :
    (fun σ : Fin d → ℝ => fun j => φ (σ j)) '' decreasing d a b = decreasing d A B := by
  ext τ
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨fun i j hij => hm (hσ.2 j) (hσ.2 i) (hσ.1 hij),
      fun j => himg ▸ mem_image_of_mem φ (hσ.2 j)⟩
  · intro hτ
    have h : ∀ j, ∃ x ∈ Ioo a b, φ x = τ j := fun j => by
      have := hτ.2 j
      rwa [← himg] at this
    choose σ hσ hφ using h
    refine ⟨σ, ⟨fun i j hij => (hm.lt_iff_lt (hσ j) (hσ i)).1 ?_, hσ⟩, funext hφ⟩
    rw [hφ, hφ]
    exact hτ.1 hij

include hm hd himg in
/-- **A change of height under an integral over decreasing sequences.** -/
theorem setIntegral_decreasing_comp (hφ' : ∀ x ∈ Ioo a b, 0 ≤ φ' x) (f : (Fin d → ℝ) → E) :
    ∫ τ in decreasing d A B, f τ =
      ∫ τ in decreasing d a b, (∏ j, φ' (τ j)) • f fun j => φ (τ j) := by
  rw [← image_comp (d := d) hm himg, integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_decreasing a b) (fun τ hτ => hasFDerivWithinAt_comp hd hτ) (injOn_comp hm)]
  refine setIntegral_congr_fun (measurableSet_decreasing a b) fun τ hτ => ?_
  show |(diagonal φ' τ).det| • _ = _
  rw [det_diagonal, abs_of_nonneg (Finset.prod_nonneg fun j _ => hφ' _ (hτ.2 j))]

end Comp

/-- The angle of the squashing map, from `0` to `π / 2` over `[-1/6, 1/6]`. -/
def squashAngle (t : ℝ) : ℝ :=
  Real.pi / 2 * Real.smoothTransition (3 * t + 1 / 2)

/-- The squashing map of height `h`: from `0` to `h` over `[-1/6, 1/6]`, flat at both ends. -/
def squash (h t : ℝ) : ℝ :=
  h * Real.sin (squashAngle t) ^ 2

/-- The angle of the squashing is smooth. -/
theorem contDiff_squashAngle : ContDiff ℝ ∞ squashAngle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))

/-- The squashing is smooth. -/
theorem contDiff_squash (h : ℝ) : ContDiff ℝ ∞ (squash h) :=
  contDiff_const.mul ((Real.contDiff_sin.comp contDiff_squashAngle).pow 2)

/-- The angle of the squashing lies between `0` and a right angle. -/
theorem squashAngle_mem (t : ℝ) : squashAngle t ∈ Icc 0 (Real.pi / 2) := by
  have h0 := Real.smoothTransition.nonneg (3 * t + 1 / 2)
  have h1 := Real.smoothTransition.le_one (3 * t + 1 / 2)
  have hπ := Real.pi_pos
  constructor <;> unfold squashAngle <;> nlinarith

/-- Inside the window the angle lies strictly between `0` and a right angle. -/
theorem squashAngle_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (-1 / 6 : ℝ) (1 / 6)) :
    squashAngle t ∈ Ioo 0 (Real.pi / 2) := by
  have h0 : 0 < Real.smoothTransition (3 * t + 1 / 2) :=
    Real.smoothTransition.pos_of_pos (by linarith [ht.1])
  have h1 : Real.smoothTransition (3 * t + 1 / 2) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one (by linarith [ht.2])
  have hπ := Real.pi_pos
  constructor <;> unfold squashAngle <;> nlinarith

/-- Below the window the angle is `0`. -/
theorem squashAngle_of_le {t : ℝ} (ht : t ≤ -1 / 6) : squashAngle t = 0 := by
  rw [squashAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- Above the window the angle is a right angle. -/
theorem squashAngle_of_ge {t : ℝ} (ht : 1 / 6 ≤ t) : squashAngle t = Real.pi / 2 := by
  rw [squashAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Below the window the squashing is `0`. -/
theorem squash_of_le (h : ℝ) {t : ℝ} (ht : t ≤ -1 / 6) : squash h t = 0 := by
  simp [squash, squashAngle_of_le ht]

/-- Above the window the squashing is `h`. -/
theorem squash_of_ge (h : ℝ) {t : ℝ} (ht : 1 / 6 ≤ t) : squash h t = h := by
  simp [squash, squashAngle_of_ge ht]

/-- The square root of the distance of a squashed height to the lower end is smooth. -/
theorem squash_eq_sq {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    squash h t = (Real.sqrt h * Real.sin (squashAngle t)) ^ 2 := by
  rw [squash, mul_pow, Real.sq_sqrt hh]

/-- The square root of the distance of a squashed height to the upper end is smooth. -/
theorem sub_squash_eq_sq {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    h - squash h t = (Real.sqrt h * Real.cos (squashAngle t)) ^ 2 := by
  rw [squash, mul_pow, Real.sq_sqrt hh, Real.cos_sq']
  ring

/-- Inside the window the squashing lies strictly between `0` and `h`. -/
theorem squash_mem {h : ℝ} (hh : 0 < h) {t : ℝ} (ht : t ∈ Ioo (-1 / 6 : ℝ) (1 / 6)) :
    squash h t ∈ Ioo 0 h := by
  obtain ⟨h0, h1⟩ := squashAngle_mem_Ioo ht
  have hs : 0 < Real.sin (squashAngle t) :=
    Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (squashAngle t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have h2 := squash_eq_sq hh.le t
  have h3 := sub_squash_eq_sq hh.le t
  have : 0 < (Real.sqrt h * Real.sin (squashAngle t)) ^ 2 := by positivity
  have : 0 < (Real.sqrt h * Real.cos (squashAngle t)) ^ 2 := by positivity
  constructor <;> linarith

/-- Inside the window the squashing has positive derivative. -/
theorem deriv_squash_pos {h : ℝ} (hh : 0 < h) {t : ℝ} (ht : t ∈ Ioo (-1 / 6 : ℝ) (1 / 6)) :
    0 < deriv (squash h) t := by
  obtain ⟨h0, h1⟩ := squashAngle_mem_Ioo ht
  have hS := Real.deriv_smoothTransition_pos (t := 3 * t + 1 / 2) (by linarith [ht.1])
    (by linarith [ht.2])
  have hang : HasDerivAt squashAngle
      (Real.pi / 2 * (deriv Real.smoothTransition (3 * t + 1 / 2) * (3 * 1))) t :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt
      |>.hasDerivAt.comp t (((hasDerivAt_id t).const_mul 3).add_const (1 / 2))).const_mul _
  have hd := ((hang.sin).pow 2).const_mul h
  have hsq : HasDerivAt (squash h) _ t := hd
  rw [hsq.deriv]
  have hs : 0 < Real.sin (squashAngle t) :=
    Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (squashAngle t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  positivity

/-- The squashing increases strictly on the closed window. -/
theorem strictMonoOn_squash {h : ℝ} (hh : 0 < h) :
    StrictMonoOn (squash h) (Icc (-1 / 6 : ℝ) (1 / 6)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_squash h).continuous.continuousOn ?_
  rw [interior_Icc]
  exact fun t ht => deriv_squash_pos hh ht

/-- The squashing maps the open window onto the open interval from `0` to `h`. -/
theorem image_squash {h : ℝ} (hh : 0 < h) :
    squash h '' Ioo (-1 / 6 : ℝ) (1 / 6) = Ioo 0 h := by
  refine Subset.antisymm (image_subset_iff.2 fun t ht => squash_mem hh ht) fun y hy => ?_
  have h1 : Ioo (squash h (-1 / 6)) (squash h (1 / 6)) ⊆
      squash h '' Ioo (-1 / 6 : ℝ) (1 / 6) :=
    intermediate_value_Ioo (by norm_num) (contDiff_squash h).continuous.continuousOn
  rw [squash_of_le h le_rfl, squash_of_ge h le_rfl] at h1
  exact h1 hy

/-- The squashing is monotone for nonnegative `h`. -/
theorem monotone_squash {h : ℝ} (hh : 0 ≤ h) : Monotone (squash h) := by
  intro s t hst
  have hmono : Monotone squashAngle := fun a b hab => mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (by linarith)) (by positivity)
  obtain ⟨hs0, hs1⟩ := squashAngle_mem s
  obtain ⟨ht0, ht1⟩ := squashAngle_mem t
  have hπ := Real.pi_pos
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith))
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht1 (hmono hst)) 2) hh

/-- The height in the window that is squashed to a height of the box. -/
def windowLevel (h y : ℝ) : ℝ :=
  Function.invFunOn (squash h) (Icc (-1 / 6 : ℝ) (1 / 6)) y

variable {h y : ℝ}

/-- Every height between `0` and `h` is the squashing of a height in the window. -/
theorem exists_squash_eq (hy : y ∈ Icc 0 h) :
    ∃ t ∈ Icc (-1 / 6 : ℝ) (1 / 6), squash h t = y := by
  have h1 : Icc (squash h (-1 / 6)) (squash h (1 / 6)) ⊆
      squash h '' Icc (-1 / 6 : ℝ) (1 / 6) :=
    intermediate_value_Icc (by norm_num) (contDiff_squash h).continuous.continuousOn
  rw [squash_of_le h le_rfl, squash_of_ge h le_rfl] at h1
  exact h1 hy

/-- The squashing of the window level of `y` is `y`. -/
theorem squash_windowLevel (hy : y ∈ Icc 0 h) : squash h (windowLevel h y) = y :=
  Function.invFunOn_eq (exists_squash_eq hy)

/-- The window level lies in the closed window. -/
theorem windowLevel_mem (hy : y ∈ Icc 0 h) : windowLevel h y ∈ Icc (-1 / 6 : ℝ) (1 / 6) :=
  Function.invFunOn_mem (exists_squash_eq hy)

/-- The window level of an inner height lies in the open window. -/
theorem windowLevel_mem_Ioo (hy : y ∈ Ioo 0 h) : windowLevel h y ∈ Ioo (-1 / 6 : ℝ) (1 / 6) := by
  have h1 := windowLevel_mem (Ioo_subset_Icc_self hy)
  have h2 := squash_windowLevel (Ioo_subset_Icc_self hy)
  refine ⟨h1.1.lt_of_ne fun e => ?_, h1.2.lt_of_ne fun e => ?_⟩
  · rw [← e, squash_of_le h le_rfl] at h2
    exact hy.1.ne h2
  · rw [e, squash_of_ge h le_rfl] at h2
    exact hy.2.ne h2.symm

/-- The window level of `y` is below `t` exactly when `y` is below the squashing of `t`. -/
theorem windowLevel_lt_iff (hh : 0 < h) (hy : y ∈ Icc 0 h) {t : ℝ}
    (ht : t ∈ Icc (-1 / 6 : ℝ) (1 / 6)) : windowLevel h y < t ↔ y < squash h t := by
  conv_rhs => rw [← squash_windowLevel hy]
  exact ((strictMonoOn_squash hh).lt_iff_lt (windowLevel_mem hy) ht).symm

/-- The window level of `y` is above `t` exactly when `y` is above the squashing of `t`. -/
theorem lt_windowLevel_iff (hh : 0 < h) (hy : y ∈ Icc 0 h) {t : ℝ}
    (ht : t ∈ Icc (-1 / 6 : ℝ) (1 / 6)) : t < windowLevel h y ↔ squash h t < y := by
  conv_rhs => rw [← squash_windowLevel hy]
  exact ((strictMonoOn_squash hh).lt_iff_lt ht (windowLevel_mem hy)).symm

/-- At an inner level `a` of the window, the square root coordinate of the box as a function of
the square root coordinate `v` of the window, on the side `s = ± 1`. -/
def rootParam (h a s v : ℝ) : ℝ :=
  v * Real.sqrt (SmoothDivision.hadamard (squash h) a (a + s * v ^ 2))

/-- The difference quotient of the squashing at an inner level is positive. -/
theorem hadamard_squash_pos (hh : 0 < h) {a : ℝ} (ha : a ∈ Ioo (-1 / 6 : ℝ) (1 / 6)) (t : ℝ) :
    0 < SmoothDivision.hadamard (squash h) a t := by
  refine intervalIntegral.integral_pos zero_lt_one ?_
    (fun x _ => (monotone_squash hh.le).deriv_nonneg) ⟨0, by simp, ?_⟩
  · exact (((contDiff_squash h).continuous_deriv (by simp)).comp
      (by fun_prop : Continuous fun x : ℝ => a + x * (t - a))).continuousOn
  · simpa using deriv_squash_pos hh ha

/-- The root parameter at an inner level is smooth. -/
theorem contDiff_rootParam (hh : 0 < h) {a : ℝ} (ha : a ∈ Ioo (-1 / 6 : ℝ) (1 / 6)) (s : ℝ) :
    ContDiff ℝ ∞ (rootParam h a s) :=
  contDiff_id.mul (ContDiff.sqrt ((SmoothDivision.contDiff_hadamard (contDiff_squash h) a).comp
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))))
    fun _ => (hadamard_squash_pos hh ha _).ne')

/-- The root parameter vanishes at `0`. -/
theorem rootParam_zero (h a s : ℝ) : rootParam h a s 0 = 0 := by
  simp [rootParam]

/-- The root parameter is odd. -/
theorem rootParam_neg (h a s v : ℝ) : rootParam h a s (-v) = -rootParam h a s v := by
  simp [rootParam]

/-- The root parameter is positive at positive arguments. -/
theorem rootParam_pos (hh : 0 < h) {a : ℝ} (ha : a ∈ Ioo (-1 / 6 : ℝ) (1 / 6)) (s : ℝ) {v : ℝ}
    (hv : 0 < v) : 0 < rootParam h a s v :=
  mul_pos hv (Real.sqrt_pos.2 (hadamard_squash_pos hh ha _))

/-- At `0` the derivative of the root parameter is the square root of that of the squashing. -/
theorem hasDerivAt_rootParam (hh : 0 < h) {a : ℝ} (ha : a ∈ Ioo (-1 / 6 : ℝ) (1 / 6)) (s : ℝ) :
    HasDerivAt (rootParam h a s) (Real.sqrt (deriv (squash h) a)) 0 := by
  have h1 : HasDerivAt (fun v => Real.sqrt (SmoothDivision.hadamard (squash h) a (a + s * v ^ 2)))
      _ 0 := ((ContDiff.sqrt ((SmoothDivision.contDiff_hadamard (contDiff_squash h) a).comp
        (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))))
        fun _ => (hadamard_squash_pos hh ha _).ne').differentiable (by simp) 0).hasDerivAt
  have h2 := (hasDerivAt_id (0 : ℝ)).mul h1
  have h3 : HasDerivAt (rootParam h a s) _ 0 := h2
  simpa [SmoothDivision.hadamard_self] using h3

/-- The square of the root parameter times `s` is the increase of the squashing from `a` to `a + s v
^ 2`. -/
theorem sq_rootParam (hh : 0 < h) {a : ℝ} (ha : a ∈ Ioo (-1 / 6 : ℝ) (1 / 6)) (s v : ℝ) :
    s * rootParam h a s v ^ 2 = squash h (a + s * v ^ 2) - squash h a := by
  rw [← SmoothDivision.sub_mul_hadamard (contDiff_squash h) a, rootParam, mul_pow,
    Real.sq_sqrt (hadamard_squash_pos hh ha _).le]
  ring

end Closing

end Kontsevich

end
