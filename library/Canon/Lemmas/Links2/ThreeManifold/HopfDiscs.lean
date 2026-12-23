import Canon.Lemmas.Manifold3.WeakReducibilityModels
import Canon.Manifold3.WeakReducibility

/-!
# Two flat discs whose boundary circles form a Hopf link

The flat unit disc and an upright disc across its boundary circle, with a complex-valued function
on space that vanishes exactly on the flat circle and winds once along the upright one.
-/

namespace Published2.HopfDiscs

open Manifold3 Manifold3.WeakReducibilityTest Set Metric Function
open scoped Manifold ContDiff

/-- The unit circle of the complex plane by an equation. -/
theorem mem_unit_sphere_iff (z : ℂ) : z ∈ sphere (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg z) zero_le_one,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow, sq, sq]

/-- The flat unit disc at height `h` about the vertical line through `(c, 0, 0)` is smooth. -/
theorem isSmoothDisc_flat (c h : ℝ) :
    IsSmoothDisc (flat c h '' closedBall 0 1) (flat c h '' sphere 0 1) := by
  obtain ⟨hf, hinj, himm⟩ := flat_spec c h
  refine ⟨flat c h, ⟨univ, isOpen_univ, subset_univ _, hf.contMDiff.contMDiffOn⟩, hinj.injOn,
    fun z _ => ?_, rfl, rfl⟩
  rw [mfderiv_eq_fderiv]
  exact himm z

/-- The upright disc of radius `3 / 4` about `(5 / 4, 0, 0)`, across the flat unit circle. -/
noncomputable def upright : ℂ → E3 :=
  param (fun z => 5 / 4 + 3 / 4 * z.re) (fun _ => 0) fun z => 3 / 4 * z.im

/-- The upright disc is smooth. -/
theorem isSmoothDisc_upright :
    IsSmoothDisc (upright '' closedBall 0 1) (upright '' sphere 0 1) := by
  have hf : ContDiff ℝ ∞ upright := contDiff_param
    (contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff)) contDiff_const
    (contDiff_const.mul Complex.imCLM.contDiff)
  let g : E3 → ℂ := fun q => Complex.equivRealProdCLM.symm ((q 0 - 5 / 4) * (4 / 3), q 2 * (4 / 3))
  have hg : ∀ z, g (upright z) = z := fun z => by
    apply Complex.ext <;> simp [g, upright, param] <;> ring
  have hgd : Differentiable ℝ g :=
    Complex.equivRealProdCLM.symm.differentiable.comp (by fun_prop)
  refine ⟨upright, ⟨univ, isOpen_univ, subset_univ _, hf.contMDiff.contMDiffOn⟩,
    (LeftInverse.injective hg).injOn, fun z _ => ?_, rfl, rfl⟩
  rw [mfderiv_eq_fderiv]
  exact injective_fderiv_of_leftInverse Filter.univ_mem (hf.differentiable (by simp) z) (hgd _)
    fun w _ => hg w

/-- The function `(|q|² - 1) + 2 q₂ i` of a point `q` of space. -/
noncomputable def linking (q : E3) : ℂ :=
  Complex.equivRealProdCLM.symm (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 - 1, 2 * q 2)

/-- The function is continuous. -/
theorem continuous_linking : Continuous linking :=
  Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)

/-- The function vanishes exactly on the flat unit circle. -/
theorem linking_eq_zero_iff (q : E3) : linking q = 0 ↔ q ∈ flat 0 0 '' sphere 0 1 := by
  constructor
  · intro hq
    have h1 : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 - 1 = 0 := congrArg Complex.re hq
    have h2 : q 2 = 0 := by
      have : 2 * q 2 = 0 := congrArg Complex.im hq
      linarith
    refine ⟨⟨q 0, q 1⟩, (mem_unit_sphere_iff _).2 ?_, ?_⟩
    · rw [h2] at h1
      linear_combination h1
    · ext i
      fin_cases i <;> simp [flat, param, h2]
  · rintro ⟨z, hz, rfl⟩
    apply Complex.ext
    · show (0 + z.re) ^ 2 + z.im ^ 2 + (0 : ℝ) ^ 2 - 1 = 0
      linear_combination (mem_unit_sphere_iff z).1 hz
    · exact mul_zero (2 : ℝ)

/-- The points of the upright circle, by the angle at which the flat circle is seen from them. -/
noncomputable def angular (u : Circle) : E3 :=
  !₂[4 / (5 - 3 * (u : ℂ).re), 0, 3 * (u : ℂ).im / (5 - 3 * (u : ℂ).re)]

/-- The denominator is positive. -/
theorem denominator_pos (u : Circle) : 0 < 5 - 3 * (u : ℂ).re := by
  have := (Complex.re_le_norm (u : ℂ)).trans_eq u.norm_coe
  linarith

/-- The parametrisation by the angle is continuous. -/
theorem continuous_angular : Continuous angular := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_const.div (by fun_prop) fun u => (denominator_pos u).ne'
  · exact continuous_const
  · exact Continuous.div (by fun_prop) (by fun_prop) fun u => (denominator_pos u).ne'

/-- Along the upright circle the function winds once around zero. -/
theorem linking_angular (u : Circle) :
    linking (angular u) = ((6 / (5 - 3 * (u : ℂ).re) : ℝ) : ℂ) * u := by
  have h5 := (denominator_pos u).ne'
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    show (4 / (5 - 3 * (u : ℂ).re)) ^ 2 + (0 : ℝ) ^ 2 +
      (3 * (u : ℂ).im / (5 - 3 * (u : ℂ).re)) ^ 2 - 1 = _
    field_simp
    linear_combination 9 * (mem_unit_sphere_iff u).1 (mem_sphere_zero_iff_norm.2 u.norm_coe)
  · rw [Complex.im_ofReal_mul]
    show 2 * (3 * (u : ℂ).im / (5 - 3 * (u : ℂ).re)) = _
    ring

/-- The parametrisation by the angle runs through the boundary circle of the upright disc. -/
theorem range_angular : range angular = upright '' sphere 0 1 := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    have h5 := (denominator_pos u).ne'
    refine ⟨⟨(5 * (u : ℂ).re - 3) / (5 - 3 * (u : ℂ).re), 4 * (u : ℂ).im / (5 - 3 * (u : ℂ).re)⟩,
      (mem_unit_sphere_iff _).2 ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h5)]
      linear_combination 16 * (mem_unit_sphere_iff u).1 (mem_sphere_zero_iff_norm.2 u.norm_coe)
    · ext i
      fin_cases i
      · simp [upright, angular, param]
        field_simp
        ring
      · simp [upright, angular, param]
      · simp [upright, angular, param]
        field_simp
  · rintro ⟨z, hz, rfl⟩
    have h5 : 5 + 3 * z.re ≠ 0 := by
      have h1 := neg_le_of_abs_le
        ((Complex.abs_re_le_norm z).trans_eq (mem_sphere_zero_iff_norm.1 hz))
      intro h
      linarith
    have hw : (⟨(5 * z.re + 3) / (5 + 3 * z.re), 4 * z.im / (5 + 3 * z.re)⟩ : ℂ) ∈
        sphere (0 : ℂ) 1 := (mem_unit_sphere_iff _).2 <| by
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 h5)]
      linear_combination 16 * (mem_unit_sphere_iff z).1 hz
    refine ⟨⟨_, hw⟩, ?_⟩
    ext i
    fin_cases i
    · simp [upright, angular, param]
      field_simp
      ring
    · simp [upright, angular, param]
    · simp [upright, angular, param]
      field_simp
      ring

/-- The two circles are disjoint. -/
theorem disjoint_circles : Disjoint (upright '' sphere 0 1) (flat 0 0 '' sphere 0 1) := by
  rw [← range_angular, disjoint_left]
  rintro _ ⟨u, rfl⟩ hu
  have h0 := (linking_eq_zero_iff _).2 hu
  rw [linking_angular] at h0
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (div_pos (by norm_num) (denominator_pos u)).ne')
    u.coe_ne_zero h0

end Published2.HopfDiscs
