/-
The circles of latitude on the unit sphere.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Circles of latitude

For `-1 < c < 1` the plane `z = c` meets the unit sphere in a circle, which is parametrised as an
immersed closed curve of period `2π`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.VirtualLink

/-- The circle of latitude `z = c` on the unit sphere, run through in the direction
`t ↦ (r cos t, r sin t, c)` with the radius `r = √(1 - c²)`. -/
def latitude (c : Set.Ioo (-1 : ℝ) 1) (t : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[√(1 - c ^ 2) * Real.cos t, √(1 - c ^ 2) * Real.sin t, c], by
    have h : 0 ≤ 1 - (c : ℝ) ^ 2 := by nlinarith [c.2.1, c.2.2]
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h1 := Real.sq_sqrt h
    have h2 := Real.sin_sq_add_cos_sq t
    simp
    nlinarith⟩

/-- The radius of a circle of latitude is positive. -/
theorem sqrt_one_sub_sq_pos (c : Set.Ioo (-1 : ℝ) 1) : 0 < √(1 - (c : ℝ) ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [c.2.1, c.2.2])

/-- A circle of latitude is smooth. -/
theorem contMDiff_latitude (c : Set.Ioo (-1 : ℝ) 1) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (latitude c) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ContMDiff.codRestrict_sphere (ContDiff.contMDiff ?_) fun t => (latitude c t).2
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul Real.contDiff_cos
  · exact contDiff_const.mul Real.contDiff_sin
  · exact contDiff_const

/-- The velocity of a circle of latitude vanishes nowhere. -/
theorem mfderiv_latitude_ne_zero (c : Set.Ioo (-1 : ℝ) 1) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (latitude c) t ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  intro h0
  have key (k : Fin 3) : deriv (fun t => (latitude c t : EuclideanSpace ℝ (Fin 3)) k) t = 0 := by
    have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (x : EuclideanSpace ℝ (Fin 3)) k)
        (latitude c t) :=
      ((EuclideanSpace.proj k).contDiff.contMDiff.comp
        (contMDiff_coe_sphere (m := 1))).mdifferentiableAt one_ne_zero
    have h2 := mfderiv_comp t h1 ((contMDiff_latitude c).mdifferentiableAt (by simp))
    rw [h0, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at h2
    rw [← fderiv_apply_one_eq_deriv]
    exact DFunLike.congr_fun h2 (1 : ℝ)
  have h3 : √(1 - (c : ℝ) ^ 2) * -Real.sin t = 0 :=
    ((Real.hasDerivAt_cos t).const_mul _).deriv.symm.trans (key 0)
  have h4 : √(1 - (c : ℝ) ^ 2) * Real.cos t = 0 :=
    ((Real.hasDerivAt_sin t).const_mul _).deriv.symm.trans (key 1)
  have h5 := Real.sin_sq_add_cos_sq t
  rw [neg_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (sqrt_one_sub_sq_pos c).ne'),
    (mul_eq_zero.1 h4).resolve_left (sqrt_one_sub_sq_pos c).ne'] at h5
  norm_num at h5

/-- Two points of circles of latitude are equal exactly if their latitudes and their angles are. -/
theorem latitude_eq_iff (c c' : Set.Ioo (-1 : ℝ) 1) (s t : ℝ) :
    latitude c s = latitude c' t ↔ c = c' ∧ Circle.exp s = Circle.exp t := by
  constructor
  · intro h
    have h0 := congrArg Subtype.val h
    have hc : c = c' := Subtype.ext (congrFun (congrArg WithLp.ofLp h0) 2)
    subst hc
    refine ⟨rfl, Circle.ext (Complex.ext ?_ ?_)⟩
    · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
      exact mul_left_cancel₀ (sqrt_one_sub_sq_pos c).ne' (congrFun (congrArg WithLp.ofLp h0) 0)
    · rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
      exact mul_left_cancel₀ (sqrt_one_sub_sq_pos c).ne' (congrFun (congrArg WithLp.ofLp h0) 1)
  · rintro ⟨rfl, h⟩
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
    simp [latitude]

end Published2.VirtualLink
