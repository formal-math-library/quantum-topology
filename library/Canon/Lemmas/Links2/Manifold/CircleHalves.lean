import Canon.Bordism.Monoidal
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# The two halves of the circle

The right and the left half of the unit circle, without the end points, are two disjoint balls of
dimension one.  The map `z ↦ z ^ 4` sends each of the arcs above and below the real axis onto a
circle, and it identifies two points of one arc exactly when they correspond to each other under the
inversion of the two balls.
-/

namespace Published2.CircleHalves

open scoped Manifold ContDiff
open BordismB Module

noncomputable section

/-- The unit circle with its counterclockwise orientation. -/
def circle : ClosedOrientedManifold 1 where
  carrier := Circle
  orientation := Surface.circleOrientation

/-- The coordinate of the Euclidean line preserves orientation. -/
theorem preserves_coordinate : (Manifold.Orientation.euclidean 1).Preserves
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation)
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
  intro u
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    (finrank_self ℝ) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (Basis.singleton (Fin 1) ℝ)
    (Basis.orientation_reindex _ _).symm rfl ?_
  rw [ContinuousLinearMap.mfderiv_eq]
  have : (Basis.singleton (Fin 1) ℝ).det (fun i =>
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = 1 := by
    simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
  exact this.symm ▸ one_pos

/-- A smooth angle function with nonzero derivative gives a local diffeomorphism to the circle. -/
theorem isLocalDiffeomorph_circleExp_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ t, deriv g t ≠ 0) :
    IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun u : EuclideanSpace ℝ (Fin 1) => Circle.exp (g (u 0)) := by
  intro u
  have h1 : IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun u : EuclideanSpace ℝ (Fin 1) => g (u 0)) u := by
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective (Filter.Eventually.of_forall
      fun v => ((hg.comp (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff).contDiffAt))
      (((hg.differentiable (by simp)) (u 0)).hasDerivAt.comp_hasFDerivAt u
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt) ?_
    constructor
    · intro v w hvw
      ext i
      fin_cases i
      simpa [hg' (u 0)] using hvw
    · intro r
      exact ⟨EuclideanSpace.single 0 ((deriv g (u 0))⁻¹ * r), by simp [hg' (u 0)]⟩
  exact IsLocalDiffeomorphAt.comp (hf := h1) (hg := Manifold.isLocalDiffeomorph_circleExp _)

/-- An angle function with positive derivative gives an orientation-preserving map to the
circle. -/
theorem preserves_circleExp_comp {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, 0 < g' t) : (Manifold.Orientation.euclidean 1).Preserves
      Surface.circleOrientation fun u : EuclideanSpace ℝ (Fin 1) => Circle.exp (g (u 0)) := by
  intro u
  have h1 := Manifold.Orientation.PreservesAt.comp (g := g)
    (f := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hg (u 0)) (hg' (u 0)) _)
    (preserves_coordinate u) (hg (u 0)).differentiableAt.mdifferentiableAt
    (ContinuousLinearMap.mdifferentiableAt _)
  exact Manifold.Orientation.PreservesAt.comp (g := Circle.exp)
    (f := g ∘ (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
    (Surface.preserves_circleExp (g (u 0))) h1
    (Manifold.mdifferentiableAt_circleExp _)
    (MDifferentiableAt.comp (g := g)
      (f := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) u
      (hg (u 0)).differentiableAt.mdifferentiableAt (ContinuousLinearMap.mdifferentiableAt _))

/-- An angle function with negative derivative gives an orientation-reversing map to the
circle. -/
theorem reverses_circleExp_comp {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, g' t < 0) : (Manifold.Orientation.euclidean 1).Reverses
      Surface.circleOrientation fun u : EuclideanSpace ℝ (Fin 1) => Circle.exp (g (u 0)) := by
  intro u
  have h1 := Manifold.Orientation.PreservesAt.comp (g := g)
    (f := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
    (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hg (u 0)) (hg' (u 0)) _)
    (preserves_coordinate u) (hg (u 0)).differentiableAt.mdifferentiableAt
    (ContinuousLinearMap.mdifferentiableAt _)
  exact Manifold.Orientation.PreservesAt.comp (g := Circle.exp)
    (f := g ∘ (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
    (Manifold.Orientation.preservesAt_neg_neg_iff.2 (Surface.preserves_circleExp (g (u 0)))) h1
    (Manifold.mdifferentiableAt_circleExp _)
    (MDifferentiableAt.comp (g := g)
      (f := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) u
      (hg (u 0)).differentiableAt.mdifferentiableAt (ContinuousLinearMap.mdifferentiableAt _))

/-- The right half of the circle, as a ball of dimension one: the point at the angle
`arctan u`. -/
def rightBall (u : EuclideanSpace ℝ (Fin 1)) : Circle := Circle.exp (Real.arctan (u 0))

/-- The left half of the circle, as a ball of dimension one: the point at the angle
`π - arctan u`. -/
def leftBall (u : EuclideanSpace ℝ (Fin 1)) : Circle := Circle.exp (Real.pi - Real.arctan (u 0))

theorem re_rightBall (u : EuclideanSpace ℝ (Fin 1)) :
    (rightBall u : ℂ).re = 1 / √(1 + u 0 ^ 2) := by
  rw [rightBall, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arctan]

theorem im_rightBall (u : EuclideanSpace ℝ (Fin 1)) :
    (rightBall u : ℂ).im = u 0 / √(1 + u 0 ^ 2) := by
  rw [rightBall, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arctan]

theorem re_leftBall (u : EuclideanSpace ℝ (Fin 1)) :
    (leftBall u : ℂ).re = -(1 / √(1 + u 0 ^ 2)) := by
  rw [leftBall, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_arctan]

theorem im_leftBall (u : EuclideanSpace ℝ (Fin 1)) :
    (leftBall u : ℂ).im = u 0 / √(1 + u 0 ^ 2) := by
  rw [leftBall, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Real.sin_arctan]

theorem injective_rightBall : Function.Injective rightBall := by
  intro u v h
  have h1 : √(1 + u 0 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hre : 1 / √(1 + u 0 ^ 2) = 1 / √(1 + v 0 ^ 2) := by
    rw [← re_rightBall, ← re_rightBall, h]
  have him : u 0 / √(1 + u 0 ^ 2) = v 0 / √(1 + v 0 ^ 2) := by
    rw [← im_rightBall, ← im_rightBall, h]
  rw [div_eq_mul_one_div, div_eq_mul_one_div (v 0), ← hre] at him
  ext i
  fin_cases i
  exact mul_right_cancel₀ (one_div_ne_zero h1) him

theorem injective_leftBall : Function.Injective leftBall := by
  intro u v h
  refine injective_rightBall ?_
  have h2 (w : EuclideanSpace ℝ (Fin 1)) :
      rightBall w = Circle.exp Real.pi * (leftBall w)⁻¹ := by
    rw [leftBall, ← Circle.exp_neg, ← Circle.exp_add, rightBall]
    congr 1
    ring
  rw [h2, h2, h]

/-- The two balls have no common point. -/
theorem rightBall_ne_leftBall (u v : EuclideanSpace ℝ (Fin 1)) : rightBall u ≠ leftBall v := by
  intro h
  have h1 : 0 < 1 / √(1 + u 0 ^ 2) := one_div_pos.2 (Real.sqrt_pos.2 (by positivity))
  have h2 : 0 < 1 / √(1 + v 0 ^ 2) := one_div_pos.2 (Real.sqrt_pos.2 (by positivity))
  have h3 := congrArg (fun z : Circle => (z : ℂ).re) h
  simp only [re_rightBall, re_leftBall] at h3
  linarith

theorem isLocalDiffeomorph_rightBall : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ rightBall :=
  isLocalDiffeomorph_circleExp_comp Real.contDiff_arctan fun t => by
    rw [(Real.hasDerivAt_arctan t).deriv]
    positivity

theorem isLocalDiffeomorph_leftBall : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ leftBall :=
  isLocalDiffeomorph_circleExp_comp (contDiff_const.sub Real.contDiff_arctan) fun t => by
    rw [((Real.hasDerivAt_arctan t).const_sub Real.pi).deriv]
    exact neg_ne_zero.2 (by positivity)

/-- The right ball preserves orientation. -/
theorem preserves_rightBall :
    (Manifold.Orientation.euclidean 1).Preserves Surface.circleOrientation rightBall :=
  preserves_circleExp_comp Real.hasDerivAt_arctan fun t => by positivity

/-- The left ball reverses orientation. -/
theorem reverses_leftBall :
    (Manifold.Orientation.euclidean 1).Reverses Surface.circleOrientation leftBall :=
  reverses_circleExp_comp (fun t => (Real.hasDerivAt_arctan t).const_sub Real.pi)
    fun t => neg_neg_of_pos (by positivity)

/-- The inversion of the line in the points `1` and `-1`. -/
theorem inversion_single {t : ℝ} :
    EuclideanGeometry.inversion 0 1 (EuclideanSpace.single (0 : Fin 1) t) =
      EuclideanSpace.single 0 t⁻¹ := by
  ext i
  fin_cases i
  by_cases ht : t = 0
  · simp [ht, EuclideanGeometry.inversion]
  · simp [EuclideanGeometry.inversion, dist_eq_norm]
    field_simp

/-- The secant of the angle of a point of the circle. -/
theorem sqrt_one_add_div_sq {z : Circle} (hz : (z : ℂ).re ≠ 0) :
    √(1 + ((z : ℂ).im / (z : ℂ).re) ^ 2) = |(z : ℂ).re|⁻¹ := by
  have h : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Complex.sq_norm_sub_sq_im (z : ℂ)
    rw [Circle.norm_coe] at this
    linarith
  have h1 : 1 + ((z : ℂ).im / (z : ℂ).re) ^ 2 = |(z : ℂ).re|⁻¹ ^ 2 := by
    rw [inv_pow, sq_abs]
    field_simp
    exact h
  rw [h1, Real.sqrt_sq (by positivity)]

/-- The points of the right half are in the right ball. -/
theorem eq_rightBall {z : Circle} (hz : 0 < (z : ℂ).re) :
    z = rightBall (EuclideanSpace.single 0 ((z : ℂ).im / (z : ℂ).re)) := by
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [re_rightBall, PiLp.single_apply, if_pos rfl, sqrt_one_add_div_sq hz.ne', abs_of_pos hz]
    simp
  · rw [im_rightBall, PiLp.single_apply, if_pos rfl, sqrt_one_add_div_sq hz.ne', abs_of_pos hz]
    field_simp

/-- The points of the left half are in the left ball. -/
theorem eq_leftBall {z : Circle} (hz : (z : ℂ).re < 0) :
    z = leftBall (EuclideanSpace.single 0 (-((z : ℂ).im / (z : ℂ).re))) := by
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [re_leftBall, PiLp.single_apply, if_pos rfl, neg_sq, sqrt_one_add_div_sq hz.ne,
      abs_of_neg hz]
    simp
  · rw [im_leftBall, PiLp.single_apply, if_pos rfl, neg_sq, sqrt_one_add_div_sq hz.ne,
      abs_of_neg hz]
    field_simp [hz.ne]

/-- Corresponding points of the two balls have the same fourth power and lie on the same side of the
real axis. -/
theorem pow_rightBall {u : EuclideanSpace ℝ (Fin 1)} (hu : u 0 ≠ 0) :
    leftBall (EuclideanGeometry.inversion 0 1 u) ^ 4 = rightBall u ^ 4 ∧
      (0 < (leftBall (EuclideanGeometry.inversion 0 1 u) : ℂ).im ↔ 0 < (rightBall u : ℂ).im) := by
  obtain ⟨t, rfl⟩ : ∃ t, u = EuclideanSpace.single 0 t :=
    ⟨u 0, by ext i; fin_cases i; simp⟩
  rw [inversion_single]
  replace hu : t ≠ 0 := by simpa using hu
  refine ⟨?_, ?_⟩
  · rw [leftBall, rightBall, ← Circle.exp_natCast_mul, ← Circle.exp_natCast_mul]
    simp only [PiLp.single_apply, if_true]
    rcases hu.lt_or_gt with h | h
    · rw [Real.arctan_inv_of_neg h]
      exact Circle.exp_eq_exp.2 ⟨3, by push_cast; ring⟩
    · rw [Real.arctan_inv_of_pos h]
      exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  · rw [im_leftBall, im_rightBall, div_pos_iff_of_pos_right (Real.sqrt_pos.2 (by positivity)),
      div_pos_iff_of_pos_right (Real.sqrt_pos.2 (by positivity))]
    simp

/-- Two points on one side of the real axis, a quarter turn apart, correspond to each other under
the inversion of the two balls. -/
theorem exists_balls_of_eq_I_mul {z w : Circle} (hz : (z : ℂ).im ≠ 0) (hw : (w : ℂ).im ≠ 0)
    (h : 0 < (z : ℂ).im ↔ 0 < (w : ℂ).im) (hzw : (w : ℂ) = Complex.I * z) :
    (∃ u, z = rightBall u ∧ w = leftBall (EuclideanGeometry.inversion 0 1 u)) ∨
      ∃ u, z = leftBall u ∧ w = rightBall (EuclideanGeometry.inversion 0 1 u) := by
  have hre : (w : ℂ).re = -(z : ℂ).im := by simp [hzw]
  have him : (w : ℂ).im = (z : ℂ).re := by simp [hzw]
  rw [him] at h hw
  rcases hw.lt_or_gt with h1 | h1
  · have h2 : (z : ℂ).im < 0 := lt_of_le_of_ne (not_lt.1 fun h2 => h1.not_gt (h.1 h2)) hz
    refine Or.inr ⟨_, eq_leftBall h1, ?_⟩
    rw [inversion_single]
    refine (eq_rightBall (by rw [hre]; linarith)).trans ?_
    rw [hre, him, div_neg, inv_neg, inv_div]
  · have h2 : 0 < (z : ℂ).im := h.2 h1
    refine Or.inl ⟨_, eq_rightBall h1, ?_⟩
    rw [inversion_single]
    refine (eq_leftBall (by rw [hre]; linarith)).trans ?_
    rw [hre, him, div_neg, neg_neg, inv_div]

/-- Two points on one side of the real axis with the same fourth power are equal or correspond to
each other under the inversion of the two balls. -/
theorem same_half_pow_iff {z w : Circle} (hz : (z : ℂ).im ≠ 0) (hw : (w : ℂ).im ≠ 0) :
    ((0 < (z : ℂ).im ↔ 0 < (w : ℂ).im) ∧ z ^ 4 = w ^ 4) ↔
      z = w ∨ (∃ u, z = rightBall u ∧ w = leftBall (EuclideanGeometry.inversion 0 1 u)) ∨
        ∃ u, z = leftBall u ∧ w = rightBall (EuclideanGeometry.inversion 0 1 u) := by
  have hii (u : EuclideanSpace ℝ (Fin 1)) :
      EuclideanGeometry.inversion 0 1 (EuclideanGeometry.inversion 0 1 u) = u :=
    EuclideanGeometry.inversion_inversion 0 one_ne_zero u
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ((w : ℂ) - z) * (w + z) * ((w - Complex.I * z) * (w + Complex.I * z)) = 0 := by
      have h4 : (z : ℂ) ^ 4 = (w : ℂ) ^ 4 := by
        exact_mod_cast congrArg (fun a : Circle => (a : ℂ)) h2
      linear_combination -h4 + ((z : ℂ) ^ 4 - z ^ 2 * w ^ 2) * Complex.I_sq
    rcases mul_eq_zero.1 h3 with h4 | h4 <;> rcases mul_eq_zero.1 h4 with h5 | h5
    · exact Or.inl (Circle.ext (sub_eq_zero.1 h5)).symm
    · have h6 : (w : ℂ).im = -(z : ℂ).im := by rw [eq_neg_of_add_eq_zero_left h5, Complex.neg_im]
      rw [h6, Left.neg_pos_iff] at h1
      rcases hz.lt_or_gt with h7 | h7
      · exact absurd (h1.2 h7) h7.not_gt
      · exact absurd (h1.1 h7) h7.not_gt
    · exact Or.inr (exists_balls_of_eq_I_mul hz hw h1 (sub_eq_zero.1 h5))
    · have h6 : (z : ℂ) = Complex.I * w := by
        rw [eq_neg_of_add_eq_zero_left h5, mul_neg, ← mul_assoc, Complex.I_mul_I]
        ring
      rcases exists_balls_of_eq_I_mul hw hz h1.symm h6 with ⟨u, h7, h8⟩ | ⟨u, h7, h8⟩
      · exact Or.inr (Or.inr ⟨_, h8, by rw [hii, h7]⟩)
      · exact Or.inr (Or.inl ⟨_, h8, by rw [hii, h7]⟩)
  · rintro (rfl | ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩)
    · exact ⟨Iff.rfl, rfl⟩
    · have h := pow_rightBall (u := u) fun hu => hz (by rw [im_rightBall, hu, zero_div])
      exact ⟨h.2.symm, h.1.symm⟩
    · have h := pow_rightBall (u := EuclideanGeometry.inversion 0 1 u) fun hu =>
        hw (by rw [im_rightBall, hu, zero_div])
      rw [hii] at h
      exact ⟨h.2, h.1⟩

open Classical in
/-- The fourth power wraps the upper and the lower half of the circle around two circles. -/
def wrap (z : Circle) : Circle ⊕ Circle :=
  if 0 < (z : ℂ).im then Sum.inl (z ^ 4) else Sum.inr (z ^ 4)

/-- Two points of the circle have the same value under `wrap` exactly when they are on one side of
the real axis and have the same fourth power. -/
theorem wrap_eq_wrap_iff (z w : Circle) :
    wrap z = wrap w ↔ (0 < (z : ℂ).im ↔ 0 < (w : ℂ).im) ∧ z ^ 4 = w ^ 4 := by
  unfold wrap
  split_ifs with h2 h3 h3 <;> simp [h2, h3]

end

end Published2.CircleHalves
