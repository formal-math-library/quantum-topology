/-
The Seifert form of the unknot's torus with one hole: the normal field, the longitude and the
meridian, and the linking numbers of their push-offs.
-/
import Canon.Lemmas.Knot.HandleSurface
import Canon.Lemmas.Knot.SeifertMatrixBand
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.FundamentalGroup.HoledTorus
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.Analysis.GaussLinking.TorusSlope
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking
import Canon.Lemmas.Analysis.GaussLinking.HopfValue

/-!
# The Seifert form of the torus with one hole

The torus with one hole `Knot.handleSurface` is a Seifert surface of genus one of the unknot.
This file computes its Seifert form.

* `Knot.handleNormal` is the unit normal field of the torus `handleFun = 0` that points into the
  solid torus; `Knot.handleSurface_velocity` says that curves in the surface have velocities
  orthogonal to it.
* `Knot.handleLongitude` and `Knot.handleMeridian` are two closed curves on the surface that
  meet in one point; by `Knot.exists_basis_handleSurface` their classes form a basis of the
  first homology of the surface.
* The four linking numbers of these curves with their push-offs are computed from the Gauss
  linking integral: a curve and its push-off lie in one plane, the pushed meridian lies inside
  the solid torus while the longitude contracts outside, and the meridian with the pushed
  longitude deforms to a Hopf link.
* `Knot.exists_seifertForm_handleSurface` collects the result: the matrix of the Seifert form
  has rows `0, 0` and `-1, 0`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- The gradient of the polynomial `handleFun`. -/
def handleGrad (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * p 0 * (p 1 ^ 2 + 2 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2) - 10), 2 * p 1 * (7 + p 0 ^ 2),
    32 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2 - 5) * (1 + p 2)]

/-- The derivative of `handleFun` is the inner product with its gradient. -/
theorem fderiv_handleFun_apply (p v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ handleFun p v = inner ℝ (handleGrad p) v := by
  rw [(hasFDerivAt_handleFun p).fderiv, proj_combination_apply, handleGrad, inner_vec3]

/-- The squared length of the gradient of `handleFun` plus the square of `handleFun`: a positive
function on `ℝ³`. -/
def handleRadicand (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * p 0 * (p 1 ^ 2 + 2 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2) - 10)) ^ 2 +
    (2 * p 1 * (7 + p 0 ^ 2)) ^ 2 + (32 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2 - 5) * (1 + p 2)) ^ 2 +
    handleFun p ^ 2

/-- The gradient of `handleFun` and `handleFun` do not vanish together. -/
theorem handleRadicand_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < handleRadicand p := by
  by_contra h
  rw [not_lt] at h
  unfold handleRadicand at h
  have h0 : handleFun p = 0 := by
    have := sq_nonneg (handleFun p)
    nlinarith [sq_nonneg (2 * p 0 * (p 1 ^ 2 + 2 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2) - 10)),
      sq_nonneg (2 * p 1 * (7 + p 0 ^ 2)),
      sq_nonneg (32 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2 - 5) * (1 + p 2))]
  have ha : 2 * p 0 * (p 1 ^ 2 + 2 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2) - 10) = 0 := by
    nlinarith [sq_nonneg (2 * p 0 * (p 1 ^ 2 + 2 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2) - 10)),
      sq_nonneg (2 * p 1 * (7 + p 0 ^ 2)),
      sq_nonneg (32 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2 - 5) * (1 + p 2)), sq_nonneg (handleFun p)]
  have hb : 2 * p 1 * (7 + p 0 ^ 2) = 0 := by
    nlinarith [sq_nonneg (2 * p 0 * (p 1 ^ 2 + 2 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2) - 10)),
      sq_nonneg (2 * p 1 * (7 + p 0 ^ 2)),
      sq_nonneg (32 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2 - 5) * (1 + p 2)), sq_nonneg (handleFun p)]
  have hc : 32 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2 - 5) * (1 + p 2) = 0 := by
    nlinarith [sq_nonneg (2 * p 0 * (p 1 ^ 2 + 2 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2) - 10)),
      sq_nonneg (2 * p 1 * (7 + p 0 ^ 2)),
      sq_nonneg (32 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2 - 5) * (1 + p 2)), sq_nonneg (handleFun p)]
  apply fderiv_handleFun_ne_zero h0
  rw [(hasFDerivAt_handleFun p).fderiv, ha, hb, hc]
  simp

/-- The unit normal field of the torus `handleFun = 0` that points to the side where `handleFun`
is negative, extended to a smooth vector field on `ℝ³`: minus the gradient of `handleFun`,
divided by `√(|grad|² + handleFun²)`. -/
def handleNormal (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (-1 / Real.sqrt (handleRadicand p)) • handleGrad p

/-- The normal field is smooth on `ℝ³`. -/
theorem contDiff_handleNormal : ContDiff ℝ ∞ handleNormal := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x i) :=
    contDiff_coord_three
  have hf : ContDiff ℝ ∞ handleFun := contMDiff_iff_contDiff.1 contMDiff_handleFun
  have hR : ContDiff ℝ ∞ handleRadicand := by
    unfold handleRadicand
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    fun_prop
  have hG : ContDiff ℝ ∞ handleGrad := by
    rw [contDiff_euclidean]
    intro j
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    fin_cases j
    · show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
        2 * p 0 * (p 1 ^ 2 + 2 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2) - 10)
      fun_prop
    · show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 2 * p 1 * (7 + p 0 ^ 2)
      fun_prop
    · show ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
        32 * (8 * (1 + p 2) ^ 2 + p 0 ^ 2 - 5) * (1 + p 2)
      fun_prop
  unfold handleNormal
  exact (contDiff_const.div (hR.sqrt fun p => (handleRadicand_pos p).ne')
    fun p => (Real.sqrt_pos.2 (handleRadicand_pos p)).ne').smul hG

/-- The normal field has length one on the torus `handleFun = 0`. -/
theorem norm_handleNormal {p : EuclideanSpace ℝ (Fin 3)} (hp : handleFun p = 0) :
    ‖handleNormal p‖ = 1 := by
  have hpos := handleRadicand_pos p
  have e : ‖handleGrad p‖ = Real.sqrt (handleRadicand p) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    congr 1
    unfold handleRadicand
    rw [hp]
    simp only [Real.norm_eq_abs, sq_abs, handleGrad]
    simp
  rw [handleNormal, norm_smul, e, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
    abs_of_pos (Real.sqrt_pos.2 hpos), one_div, inv_mul_cancel₀ (Real.sqrt_pos.2 hpos).ne']

/-- For a curve that stays in the torus with one hole from time `0` on, with velocity `w` at
time `0`: the velocity is orthogonal to the normal field, and if the curve starts at the point
`unknot i t` of the boundary then the determinant of `w`, the normal vector and the velocity of
the unknot is non-negative. -/
theorem handleSurface_velocity {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {w : EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ s, 0 ≤ s → γ s ∈ handleSurface) (hw : HasDerivWithinAt γ w (Set.Ici 0) 0) :
    inner ℝ (handleNormal (γ 0)) w = 0 ∧
      ∀ (i : Fin 1) (t : ℝ), γ 0 = unknot i t →
        0 ≤ (Matrix.of ![w.ofLp, (handleNormal (γ 0)).ofLp, (deriv (unknot i) t).ofLp]).det := by
  have hp0 := hγ 0 le_rfl
  have hL : inner ℝ (handleGrad (γ 0)) w = 0 := by
    rw [← fderiv_handleFun_apply]
    have h1 : HasDerivWithinAt (fun s => handleFun (γ s)) (fderiv ℝ handleFun (γ 0) w)
        (Set.Ici 0) 0 :=
      (hasFDerivAt_handleFun (γ 0)).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hw
    have h2 : HasDerivWithinAt (fun s => handleFun (γ s)) 0 (Set.Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (0 : ℝ)).congr
        (fun s hs => (hγ s hs).1) hp0.1
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 Set.self_mem_Ici).eq_deriv _ h1 h2
  refine ⟨?_, fun i t h0 => ?_⟩
  · rw [handleNormal, inner_smul_left, hL, mul_zero]
  · have hz : w 2 ≤ 0 := by
      have h1 : HasDerivWithinAt (fun s => γ s 2) (w 2) (Set.Ici 0) 0 :=
        (hasFDerivAt_coord 2 (γ 0)).comp_hasDerivWithinAt (0 : ℝ) hw
      refine nonpos_of_hasDerivWithinAt_Ici h1 fun s hs => ?_
      have h3 : γ 0 2 = 0 := by rw [h0]; rfl
      rw [h3]
      exact (hγ s hs).2
    have e0 : γ 0 0 = Real.cos t := by rw [h0]; rfl
    have e1 : γ 0 1 = Real.sin t := by rw [h0]; rfl
    have e2 : γ 0 2 = 0 := by rw [h0]; rfl
    have hcs := Real.cos_sq_add_sin_sq t
    rw [handleGrad, inner_vec3, e0, e1, e2] at hL
    have hk : (-1 / Real.sqrt (handleRadicand (γ 0))) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
    rw [deriv_unknot, handleNormal, handleGrad, det_vec3, e0, e1, e2]
    refine mul_nonneg_of_nonpos_of_nonpos hk ?_
    have hA : 0 < 2 * (7 + Real.cos t ^ 2) := by positivity
    have key : (w 0 * (2 * Real.sin t * (7 + Real.cos t ^ 2) * 0 -
          32 * (8 * (1 + 0) ^ 2 + Real.cos t ^ 2 - 5) * (1 + 0) * Real.cos t) -
        w 1 * (2 * Real.cos t * (Real.sin t ^ 2 + 2 * (8 * (1 + 0) ^ 2 + Real.cos t ^ 2) - 10) * 0 -
          32 * (8 * (1 + 0) ^ 2 + Real.cos t ^ 2 - 5) * (1 + 0) * -Real.sin t) +
        w 2 * (2 * Real.cos t * (Real.sin t ^ 2 + 2 * (8 * (1 + 0) ^ 2 + Real.cos t ^ 2) - 10) *
          Real.cos t - 2 * Real.sin t * (7 + Real.cos t ^ 2) * -Real.sin t)) *
        (2 * (7 + Real.cos t ^ 2)) =
        w 2 * ((32 * (3 + Real.cos t ^ 2)) ^ 2 + (2 * (7 + Real.cos t ^ 2)) ^ 2) := by
      linear_combination (-(32 * (3 + Real.cos t ^ 2))) * hL +
        (w 0 * Real.cos t * (192 + 64 * Real.cos t ^ 2) +
          w 2 * (196 + 84 * Real.cos t ^ 2 + 8 * Real.cos t ^ 4)) * hcs
    by_contra hpos
    rw [not_le] at hpos
    have h5 := mul_pos hpos hA
    rw [key] at h5
    have h6 : w 2 * ((32 * (3 + Real.cos t ^ 2)) ^ 2 + (2 * (7 + Real.cos t ^ 2)) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hz (by positivity)
    linarith

/-- The torus with one hole in angle coordinates. -/
def handleAngleSet : Set (Circle × Circle) := {p | Surface.torusParam p 0 ≤ √8 / 3}

/-- The angle coordinates on the part of the standard torus below the height `√8 / 3` of its
first coordinate: the restriction of the standard parametrisation of the torus. -/
def handleAngleHomeomorph : handleAngleSet ≃ₜ
    ↥{Q : EuclideanSpace ℝ (Fin 3) | Q ∈ Surface.standard 1 ∧ Q 0 ≤ √8 / 3} where
  toFun p := ⟨Surface.torusParam p.1, Surface.torusParam_mem p.1, p.2⟩
  invFun Q := ⟨Surface.torusHomeomorphStandard.symm ⟨Q.1, Q.2.1⟩, by
    have h : Surface.torusParam (Surface.torusHomeomorphStandard.symm ⟨Q.1, Q.2.1⟩) = Q.1 :=
      congrArg Subtype.val (Surface.torusHomeomorphStandard.apply_symm_apply ⟨Q.1, Q.2.1⟩)
    show Surface.torusParam (Surface.torusHomeomorphStandard.symm ⟨Q.1, Q.2.1⟩) 0 ≤ √8 / 3
    rw [h]
    exact Q.2.2⟩
  left_inv p := Subtype.ext (Surface.torusHomeomorphStandard.symm_apply_apply p.1)
  right_inv Q := by
    have h : Surface.torusParam (Surface.torusHomeomorphStandard.symm ⟨Q.1, Q.2.1⟩) = Q.1 :=
      congrArg Subtype.val (Surface.torusHomeomorphStandard.apply_symm_apply ⟨Q.1, Q.2.1⟩)
    exact Subtype.ext h
  continuous_toFun := (Surface.continuous_torusParam.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun Q : ↥{Q : EuclideanSpace ℝ (Fin 3) |
        Q ∈ Surface.standard 1 ∧ Q 0 ≤ √8 / 3} =>
        Surface.torusHomeomorphStandard.symm ⟨Q.1, Q.2.1⟩ :=
      Surface.torusHomeomorphStandard.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)
    exact h.subtype_mk _

/-- The parametrisation of the torus with one hole by two angles. -/
def handleParam : handleAngleSet ≃ₜ handleSurface :=
  handleAngleHomeomorph.trans handleSurfaceHomeomorph.symm

/-- The formula for the parametrisation of the torus with one hole in the coordinates of the
standard torus. -/
theorem handleParam_coe (p : handleAngleSet) :
    (handleParam p : EuclideanSpace ℝ (Fin 3)) =
      Surface.point₃ (3 * Surface.torusParam p.1 1)
        (9 * Surface.torusParam p.1 2 / √(7 + 9 * Surface.torusParam p.1 1 ^ 2))
        (3 * Surface.torusParam p.1 0 / √8 - 1) := by
  have h1 : (handleParam p : EuclideanSpace ℝ (Fin 3)) =
      handleHomeomorph.symm (Surface.torusParam p.1) := by
    have h2 : handleHomeomorph (handleParam p : EuclideanSpace ℝ (Fin 3)) =
        Surface.torusParam p.1 := by
      have h3 : handleSurfaceHomeomorph (handleParam p) = handleAngleHomeomorph p :=
        handleSurfaceHomeomorph.apply_symm_apply _
      exact congrArg Subtype.val h3
    rw [← h2, Homeomorph.symm_apply_apply]
  rw [h1]
  rfl

/-- The square root of `8` lies strictly between `2` and `3`. -/
theorem sqrt_eight_bounds : 2 < √8 ∧ √8 < 3 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

/-- The real part of the base point `exp π * 1` of the circle is `-1`. -/
theorem re_exp_pi_mul_one : ((Circle.exp Real.pi * 1 : Circle) : ℂ).re = -1 := by
  rw [mul_one, Circle.re_exp, Real.cos_pi]

/-- The imaginary part of the base point `exp π * 1` of the circle is `0`. -/
theorem im_exp_pi_mul_one : ((Circle.exp Real.pi * 1 : Circle) : ℂ).im = 0 := by
  rw [mul_one, Circle.im_exp, Real.sin_pi]

/-- The real part of `exp π * exp t` is `-cos t`. -/
theorem re_exp_pi_mul_exp (t : ℝ) :
    ((Circle.exp Real.pi * Circle.exp t : Circle) : ℂ).re = -Real.cos t := by
  rw [← Circle.exp_add, Circle.re_exp, add_comm, Real.cos_add_pi]

/-- The imaginary part of `exp π * exp t` is `-sin t`. -/
theorem im_exp_pi_mul_exp (t : ℝ) :
    ((Circle.exp Real.pi * Circle.exp t : Circle) : ℂ).im = -Real.sin t := by
  rw [← Circle.exp_add, Circle.im_exp, add_comm, Real.sin_add_pi]

/-- The set of angle coordinates of the torus with one hole is closed under lowering the real
parts of both angles. -/
theorem handleAngleSet_lower (p q : Circle × Circle) (hp : p ∈ handleAngleSet)
    (h1 : (q.1 : ℂ).re ≤ (p.1 : ℂ).re) (h2 : (q.2 : ℂ).re ≤ (p.2 : ℂ).re) :
    q ∈ handleAngleSet := by
  have hp' : √(5 / 9 + 4 / 9 * (p.2 : ℂ).re) * (p.1 : ℂ).re ≤ √8 / 3 := hp
  show √(5 / 9 + 4 / 9 * (q.2 : ℂ).re) * (q.1 : ℂ).re ≤ √8 / 3
  rcases le_or_gt (q.1 : ℂ).re 0 with h0 | h0
  · have h3 : √(5 / 9 + 4 / 9 * (q.2 : ℂ).re) * (q.1 : ℂ).re ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h0
    have h4 := sqrt_eight_bounds.1
    linarith
  · have h3 : √(5 / 9 + 4 / 9 * (q.2 : ℂ).re) ≤ √(5 / 9 + 4 / 9 * (p.2 : ℂ).re) :=
      Real.sqrt_le_sqrt (by linarith)
    exact (mul_le_mul h3 h1 h0.le (Real.sqrt_nonneg _)).trans hp'

/-- The point with both angles `1` lies in the removed disc, not in the torus with one hole. -/
theorem one_one_notMem_handleAngleSet : ((1 : Circle), (1 : Circle)) ∉ handleAngleSet := by
  intro h
  have h' : √(5 / 9 + 4 / 9 * ((1 : Circle) : ℂ).re) * ((1 : Circle) : ℂ).re ≤ √8 / 3 := h
  have e : (5 / 9 + 4 / 9 * ((1 : Circle) : ℂ).re : ℝ) = 1 := by
    simp
    norm_num
  rw [e, Real.sqrt_one] at h'
  have h4 := sqrt_eight_bounds.2
  simp at h'
  linarith

/-- The circle with second angle `exp π` lies in the torus with one hole. -/
theorem mem_handleAngleSet_fst (a : Circle) : (a, Circle.exp Real.pi * 1) ∈ handleAngleSet := by
  show √(5 / 9 + 4 / 9 * ((Circle.exp Real.pi * 1 : Circle) : ℂ).re) * (a : ℂ).re ≤ √8 / 3
  have e : (5 / 9 + 4 / 9 * ((Circle.exp Real.pi * 1 : Circle) : ℂ).re : ℝ) = (1 / 3) ^ 2 := by
    rw [re_exp_pi_mul_one]
    norm_num
  rw [e, Real.sqrt_sq (by norm_num)]
  have h1 := (Surface.circle_re_mem a).2
  have h4 := sqrt_eight_bounds.1
  linarith

/-- The circle with first angle `exp π` lies in the torus with one hole. -/
theorem mem_handleAngleSet_snd (b : Circle) : (Circle.exp Real.pi * 1, b) ∈ handleAngleSet := by
  show √(5 / 9 + 4 / 9 * (b : ℂ).re) * ((Circle.exp Real.pi * 1 : Circle) : ℂ).re ≤ √8 / 3
  rw [re_exp_pi_mul_one]
  have h1 := Real.sqrt_nonneg (5 / 9 + 4 / 9 * (b : ℂ).re)
  have h4 := sqrt_eight_bounds.1
  linarith

/-- The longitude of the torus with one hole: the closed curve in the plane `y = 0` that runs
once around the hole of the torus, the ellipse `x ^ 2 + 8 * (z + 1) ^ 2 = 1`. -/
def handleLongitude (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Surface.point₃ (-Real.sin t) 0 (-Real.cos t / √8 - 1)

/-- The meridian of the torus with one hole: the closed curve in the plane `x = 0` that runs
once around the tube of the torus. It meets the longitude in the one point `(0, 0, -1/√8 - 1)`. -/
def handleMeridian (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Surface.point₃ 0 (-4 * Real.sin t / √7) (-3 * √(5 / 9 - 4 / 9 * Real.cos t) / √8 - 1)

/-- The parametrisation carries the first coordinate circle of the angle coordinates to the
longitude. -/
theorem handleParam_loopFst (t : ℝ) :
    (handleParam (FundamentalGroup.holedTorusLoopFst mem_handleAngleSet_fst (Circle.exp t)) :
      EuclideanSpace ℝ (Fin 3)) = handleLongitude t := by
  rw [handleParam_coe]
  show Surface.point₃ (3 * Surface.torusParam (Circle.exp Real.pi * Circle.exp t,
      Circle.exp Real.pi * 1) 1) (9 * Surface.torusParam (Circle.exp Real.pi * Circle.exp t,
      Circle.exp Real.pi * 1) 2 / √(7 + 9 * Surface.torusParam (Circle.exp Real.pi * Circle.exp t,
      Circle.exp Real.pi * 1) 1 ^ 2)) (3 * Surface.torusParam (Circle.exp Real.pi * Circle.exp t,
      Circle.exp Real.pi * 1) 0 / √8 - 1) = _
  have e : (5 / 9 + 4 / 9 * ((Circle.exp Real.pi * 1 : Circle) : ℂ).re : ℝ) = (1 / 3) ^ 2 := by
    rw [re_exp_pi_mul_one]
    norm_num
  rw [Surface.torusParam_apply_zero, Surface.torusParam_apply_one, Surface.torusParam_apply_two]
  simp only [e, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3), re_exp_pi_mul_exp,
    im_exp_pi_mul_exp, im_exp_pi_mul_one]
  unfold handleLongitude
  congr 1
  · ring
  · simp
  · ring

/-- The parametrisation carries the second coordinate circle of the angle coordinates to the
meridian. -/
theorem handleParam_loopSnd (t : ℝ) :
    (handleParam (FundamentalGroup.holedTorusLoopSnd mem_handleAngleSet_snd (Circle.exp t)) :
      EuclideanSpace ℝ (Fin 3)) = handleMeridian t := by
  rw [handleParam_coe]
  show Surface.point₃ (3 * Surface.torusParam (Circle.exp Real.pi * 1,
      Circle.exp Real.pi * Circle.exp t) 1) (9 * Surface.torusParam (Circle.exp Real.pi * 1,
      Circle.exp Real.pi * Circle.exp t) 2 / √(7 + 9 * Surface.torusParam (Circle.exp Real.pi * 1,
      Circle.exp Real.pi * Circle.exp t) 1 ^ 2)) (3 * Surface.torusParam (Circle.exp Real.pi * 1,
      Circle.exp Real.pi * Circle.exp t) 0 / √8 - 1) = _
  rw [Surface.torusParam_apply_zero, Surface.torusParam_apply_one, Surface.torusParam_apply_two]
  simp only [re_exp_pi_mul_exp, im_exp_pi_mul_exp, im_exp_pi_mul_one, re_exp_pi_mul_one]
  unfold handleMeridian
  congr 1
  · ring
  · simp
    ring
  · ring_nf

/-- The two closed curves on the torus with one hole whose classes form a basis of its first
homology: the longitude (index `0`) and the meridian (index `1`). -/
def handleBasisLoop (i : Fin 2) : C(Circle, handleSurface) :=
  (handleParam : C(handleAngleSet, handleSurface)).comp
    (![FundamentalGroup.holedTorusLoopFst mem_handleAngleSet_fst,
      FundamentalGroup.holedTorusLoopSnd mem_handleAngleSet_snd] i)

/-- The closed curve of index `0` is the longitude. -/
theorem handleBasisLoop_zero_exp (t : ℝ) :
    (handleBasisLoop 0 (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = handleLongitude t :=
  handleParam_loopFst t

/-- The closed curve of index `1` is the meridian. -/
theorem handleBasisLoop_one_exp (t : ℝ) :
    (handleBasisLoop 1 (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = handleMeridian t :=
  handleParam_loopSnd t

/-- The meridian lies on the torus with one hole. -/
theorem handleMeridian_mem (t : ℝ) : handleMeridian t ∈ handleSurface := by
  rw [← handleBasisLoop_one_exp]
  exact (handleBasisLoop 1 (Circle.exp t)).2

/-- The classes of the longitude and of the meridian form a basis of the first homology of the
torus with one hole. -/
theorem exists_basis_handleSurface :
    ∃ (x₀ : handleSurface) (b : Module.Basis (Fin 2) ℤ
        (Additive (Abelianization (FundamentalGroup handleSurface x₀)))),
      ∀ i, ∃ g : FundamentalGroup handleSurface x₀,
        FundamentalGroup.RepresentsLoop g (handleBasisLoop i) ∧
          b i = Additive.ofMul (Abelianization.of g) := by
  obtain ⟨b, hb0, hb1⟩ := FundamentalGroup.exists_basis_holedTorus handleAngleSet_lower
    one_one_notMem_handleAngleSet mem_handleAngleSet_fst mem_handleAngleSet_snd
  obtain ⟨b', hb'⟩ := FundamentalGroup.exists_basis_of_homeomorph handleParam b
    ![FundamentalGroup.holedTorusLoopFst mem_handleAngleSet_fst,
      FundamentalGroup.holedTorusLoopSnd mem_handleAngleSet_snd] (fun i => by
        fin_cases i
        · exact ⟨_, FundamentalGroup.representsLoop_circleClass _, hb0⟩
        · exact ⟨_, FundamentalGroup.representsLoop_holedTorusClassSnd _ _, hb1⟩)
  exact ⟨_, b', hb'⟩

/-- A point of `ℝ³` whose three coordinates depend smoothly on a parameter depends smoothly on
it. -/
theorem contDiff_point₃ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    {a b c : X → ℝ} (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b) (hc : ContDiff ℝ n c) :
    ContDiff ℝ n fun x => Surface.point₃ (a x) (b x) (c x) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact hc

/-- The longitude is a smooth curve. -/
theorem contDiff_handleLongitude : ContDiff ℝ ∞ handleLongitude := by
  unfold handleLongitude
  exact contDiff_point₃ Real.contDiff_sin.neg contDiff_const
    ((Real.contDiff_cos.neg.div_const _).sub contDiff_const)

/-- The meridian is a smooth curve. -/
theorem contDiff_handleMeridian : ContDiff ℝ ∞ handleMeridian := by
  unfold handleMeridian
  have h : ContDiff ℝ ∞ fun t : ℝ => √(5 / 9 - 4 / 9 * Real.cos t) :=
    (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)).sqrt fun t => by
      have := Real.cos_le_one t
      linarith
  exact contDiff_point₃ contDiff_const ((contDiff_const.mul Real.contDiff_sin).div_const _)
    (((contDiff_const.mul h).div_const _).sub contDiff_const)

/-- The longitude is periodic with period `2π`. -/
theorem periodic_handleLongitude : Function.Periodic handleLongitude (2 * Real.pi) := fun t => by
  simp [handleLongitude]

/-- The meridian is periodic with period `2π`. -/
theorem periodic_handleMeridian : Function.Periodic handleMeridian (2 * Real.pi) := fun t => by
  simp [handleMeridian]

/-- The longitude does not link its push-off: both curves lie in the plane `y = 0`. -/
theorem linkingIntegral_handleLongitude_pushOff (ε : ℝ) :
    linkingIntegral handleLongitude
      (fun t => handleLongitude t + ε • handleNormal (handleLongitude t)) = 0 :=
  GaussLinking.gaussLinking_eq_zero_of_snd_fst_eq (fun _ => rfl) fun t => by
    show (handleLongitude t + ε • handleNormal (handleLongitude t)) 1 = 0
    simp [handleNormal, handleGrad, handleLongitude]

/-- The meridian does not link its push-off: both curves lie in the plane `x = 0`. -/
theorem linkingIntegral_handleMeridian_pushOff (ε : ℝ) :
    linkingIntegral handleMeridian
      (fun t => handleMeridian t + ε • handleNormal (handleMeridian t)) = 0 :=
  GaussLinking.gaussLinking_eq_zero_of_fst_eq (k := 0) (fun _ => rfl) fun t => by
    show (handleMeridian t + ε • handleNormal (handleMeridian t)) 0 = 0
    simp [handleNormal, handleGrad, handleMeridian]

/-- The derivative of `handleFun` along the line through `p` with direction `v`. -/
theorem hasDerivAt_handleFun_line (p v : EuclideanSpace ℝ (Fin 3)) (e : ℝ) :
    HasDerivAt (fun e : ℝ => handleFun (p + e • v)) (inner ℝ (handleGrad (p + e • v)) v) e := by
  have h1 : HasDerivAt (fun e : ℝ => p + e • v) v e := by
    simpa using ((hasDerivAt_id e).smul_const v).const_add p
  have h2 := (hasFDerivAt_handleFun (p + e • v)).differentiableAt.hasFDerivAt.comp_hasDerivAt e h1
  rw [fderiv_handleFun_apply] at h2
  exact h2

/-- For all small positive `ε`, pushing a point of the torus with one hole by `ε` along the
normal field moves it into the solid torus `handleFun < 0`. -/
theorem eventually_handleFun_add_smul_neg :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ handleSurface, handleFun (p + ε • handleNormal p) < 0 := by
  have hG : Continuous handleGrad := by
    have hc : ∀ i : Fin 3, Continuous (fun x : EuclideanSpace ℝ (Fin 3) => x i) := fun i =>
      (contDiff_coord_three i).continuous
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    exact Surface.continuous_point₃ (by fun_prop) (by fun_prop) (by fun_prop)
  have hN : Continuous handleNormal := contDiff_handleNormal.continuous
  have hD : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      inner ℝ (handleGrad (q.2 + q.1 • handleNormal q.2)) (handleNormal q.2) := by
    exact (hG.comp (continuous_snd.add (continuous_fst.smul (hN.comp continuous_snd)))).inner
      (hN.comp continuous_snd)
  have hK : IsCompact handleSurface :=
    isCompact_iff_compactSpace.2 isOfType_handleSurface.compactSpace
  have hn : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin 3) |
      inner ℝ (handleGrad (q.2 + q.1 • handleNormal q.2)) (handleNormal q.2) < 0} :=
    isOpen_lt hD continuous_const
  have hsub : ({0} : Set ℝ) ×ˢ handleSurface ⊆ {q : ℝ × EuclideanSpace ℝ (Fin 3) |
      inner ℝ (handleGrad (q.2 + q.1 • handleNormal q.2)) (handleNormal q.2) < 0} := by
    rintro ⟨e, p⟩ ⟨he, hp⟩
    rw [Set.mem_singleton_iff] at he
    subst he
    have hR := handleRadicand_pos p
    have hsq : inner ℝ (handleGrad p) (handleGrad p) = handleRadicand p := by
      rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq, Fin.sum_univ_three,
        Real.sq_sqrt (by positivity)]
      unfold handleRadicand
      rw [hp.1]
      simp only [Real.norm_eq_abs, sq_abs, handleGrad]
      simp
    show inner ℝ (handleGrad (p + (0 : ℝ) • handleNormal p)) (handleNormal p) < 0
    rw [zero_smul, add_zero, handleNormal, inner_smul_right, hsq]
    have h3 : -1 / √(handleRadicand p) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.2 hR)
    exact mul_neg_of_neg_of_pos h3 hR
  obtain ⟨u, v, hu, -, h0u, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton hK hn hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε p hp
  have hanti : StrictAntiOn (fun e : ℝ => handleFun (p + e • handleNormal p)) (Set.Icc 0 ε) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 ε)
      (fun e _ => (hasDerivAt_handleFun_line p _ e).continuousAt.continuousWithinAt) ?_
    intro e he
    rw [interior_Icc] at he
    rw [(hasDerivAt_handleFun_line p _ e).deriv]
    have hmem : (e, p) ∈ u ×ˢ v := by
      refine ⟨hball ?_, hKv hp⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he.1]
      exact he.2.trans hε.2
    have h5 := huv hmem
    rw [Set.mem_ofPred_eq] at h5
    exact h5
  have h := hanti (Set.left_mem_Icc.2 hε.1.le) (Set.right_mem_Icc.2 hε.1.le) hε.1
  simp only [zero_smul, add_zero] at h
  rw [hp.1] at h
  exact h

/-- The longitude does not link the push-off of the meridian, for all small positive push-off
distances: the push-off lies inside the solid torus, and the longitude shrinks to a point of
the plane `y = 0` through the outside. -/
theorem eventually_linkingIntegral_handleLongitude_handleMeridian :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), linkingIntegral handleLongitude
      (fun t => handleMeridian t + ε • handleNormal (handleMeridian t)) = 0 := by
  filter_upwards [eventually_handleFun_add_smul_neg] with ε hε
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hlam : ContDiff ℝ 2 fun p : ℝ × ℝ => 1 - Real.smoothTransition p.1 :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)
  have hs : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  have hc : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => Surface.point₃
      (-((1 - Real.smoothTransition p.1) * Real.sin p.2)) 0
      (-((1 - Real.smoothTransition p.1) * Real.cos p.2) / √8 - 1) :=
    contDiff_point₃ (hlam.mul hs).neg contDiff_const
      (((hlam.mul hc).neg.div_const _).sub contDiff_const)
  have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      handleMeridian p.2 + ε • handleNormal (handleMeridian p.2) := by
    have hm : ContDiff ℝ 2 fun p : ℝ × ℝ => handleMeridian p.2 :=
      (contDiff_handleMeridian.of_le ENat.LEInfty.out).comp contDiff_snd
    exact hm.add (((contDiff_handleNormal.of_le ENat.LEInfty.out).comp hm).const_smul ε)
  have key := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s => Surface.point₃ (-((1 - Real.smoothTransition u) * Real.sin s)) 0
      (-((1 - Real.smoothTransition u) * Real.cos s) / √8 - 1))
    (g₂ := fun _ t => handleMeridian t + ε • handleNormal (handleMeridian t)) h1 h2
    (fun u s => by simp) (fun _ t => by simp only [periodic_handleMeridian t])
    (fun u s t h => by
      have hneg := hε _ (handleMeridian_mem t)
      rw [← h] at hneg
      have hl := hσ u
      have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
      have h8' : √8 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      have hcs := Real.cos_sq_add_sin_sq s
      have e : handleFun (Surface.point₃ (-((1 - Real.smoothTransition u) * Real.sin s)) 0
          (-((1 - Real.smoothTransition u) * Real.cos s) / √8 - 1)) =
          (9 - (1 - Real.smoothTransition u) ^ 2) * (1 - (1 - Real.smoothTransition u) ^ 2) := by
        unfold handleFun
        simp only [Surface.point₃_zero, Surface.point₃_one, Surface.point₃_two]
        have e1 : 8 * (1 + (-((1 - Real.smoothTransition u) * Real.cos s) / √8 - 1)) ^ 2 =
            (1 - Real.smoothTransition u) ^ 2 * Real.cos s ^ 2 := by
          field_simp
          rw [h8]
          ring
        rw [e1]
        have e2 : (1 - Real.smoothTransition u) ^ 2 * Real.cos s ^ 2 +
            (-((1 - Real.smoothTransition u) * Real.sin s)) ^ 2 =
            (1 - Real.smoothTransition u) ^ 2 := by
          linear_combination (1 - Real.smoothTransition u) ^ 2 * hcs
        rw [e2]
        ring
      rw [e] at hneg
      have h3 : 0 ≤ (9 - (1 - Real.smoothTransition u) ^ 2) *
          (1 - (1 - Real.smoothTransition u) ^ 2) := by
        apply mul_nonneg <;> nlinarith [hl.1, hl.2]
      linarith) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_mul,
    sub_self, zero_mul, neg_zero, zero_div, zero_sub] at key
  have e0 : (fun s => Surface.point₃ (-Real.sin s) 0 (-Real.cos s / √8 - 1)) =
      handleLongitude := rfl
  rw [e0] at key
  rw [key]
  exact GaussLinking.gaussLinking_const_left _ _ _

/-- The gradient along the longitude. -/
theorem handleGrad_handleLongitude (t : ℝ) :
    handleGrad (handleLongitude t) =
      Surface.point₃ (16 * Real.sin t) 0 (128 * Real.cos t / √8) := by
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have h8' : √8 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hcs := Real.cos_sq_add_sin_sq t
  have e1 : 8 * (1 + (-Real.cos t / √8 - 1)) ^ 2 + (-Real.sin t) ^ 2 = 1 := by
    have : 8 * (1 + (-Real.cos t / √8 - 1)) ^ 2 = Real.cos t ^ 2 := by
      field_simp
      rw [h8]
      ring
    rw [this]
    linarith
  unfold handleGrad handleLongitude Surface.point₃
  congr 1
  ext j
  fin_cases j
  · show 2 * -Real.sin t * ((0 : ℝ) ^ 2 + 2 * (8 * (1 + (-Real.cos t / √8 - 1)) ^ 2 +
      (-Real.sin t) ^ 2) - 10) = 16 * Real.sin t
    rw [e1]
    ring
  · show 2 * (0 : ℝ) * (7 + (-Real.sin t) ^ 2) = 0
    ring
  · show 32 * (8 * (1 + (-Real.cos t / √8 - 1)) ^ 2 + (-Real.sin t) ^ 2 - 5) *
      (1 + (-Real.cos t / √8 - 1)) = 128 * Real.cos t / √8
    rw [e1]
    ring

/-- The radicand along the longitude is at least 256. -/
theorem le_handleRadicand_handleLongitude (t : ℝ) :
    256 ≤ handleRadicand (handleLongitude t) := by
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have h8' : √8 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hcs := Real.cos_sq_add_sin_sq t
  have hg := handleGrad_handleLongitude t
  have h0 : 2 * handleLongitude t 0 * (handleLongitude t 1 ^ 2 +
      2 * (8 * (1 + handleLongitude t 2) ^ 2 + handleLongitude t 0 ^ 2) - 10) =
      16 * Real.sin t := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hg
  have h2 : 32 * (8 * (1 + handleLongitude t 2) ^ 2 + handleLongitude t 0 ^ 2 - 5) *
      (1 + handleLongitude t 2) = 128 * Real.cos t / √8 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hg
  unfold handleRadicand
  rw [h0, h2]
  have e : (128 * Real.cos t / √8) ^ 2 = 2048 * Real.cos t ^ 2 := by
    rw [div_pow, mul_pow, h8]
    ring
  rw [e]
  nlinarith [sq_nonneg (2 * handleLongitude t 1 * (7 + handleLongitude t 0 ^ 2)),
    sq_nonneg (handleFun (handleLongitude t)), sq_nonneg (Real.cos t)]

/-- The push-off of the longitude. -/
theorem handleLongitude_add_smul (ε t : ℝ) :
    handleLongitude t + ε • handleNormal (handleLongitude t) =
      Surface.point₃
        (-((1 + 16 * (ε / √(handleRadicand (handleLongitude t)))) * Real.sin t)) 0
        (-((1 + 128 * (ε / √(handleRadicand (handleLongitude t)))) * Real.cos t) / √8 - 1) := by
  rw [handleNormal, handleGrad_handleLongitude]
  unfold handleLongitude Surface.point₃
  ext j
  fin_cases j
  · show -Real.sin t + ε * (-1 / √(handleRadicand (Surface.point₃ (-Real.sin t) 0
      (-Real.cos t / √8 - 1))) * (16 * Real.sin t)) = _
    show _ = -((1 + 16 * (ε / √(handleRadicand (Surface.point₃ (-Real.sin t) 0
      (-Real.cos t / √8 - 1))))) * Real.sin t)
    ring
  · show (0 : ℝ) + ε * (-1 / √(handleRadicand (Surface.point₃ (-Real.sin t) 0
      (-Real.cos t / √8 - 1))) * 0) = 0
    ring
  · show -Real.cos t / √8 - 1 + ε * (-1 / √(handleRadicand (Surface.point₃ (-Real.sin t) 0
      (-Real.cos t / √8 - 1))) * (128 * Real.cos t / √8)) =
      -((1 + 128 * (ε / √(handleRadicand (Surface.point₃ (-Real.sin t) 0
      (-Real.cos t / √8 - 1))))) * Real.cos t) / √8 - 1
    ring

/-- The circle of radius `1 / 2` in the plane `y = 0` around the point `(0, 0, -1/√8 - 1)` where
the longitude and the meridian meet. -/
def handleCircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Surface.point₃ (-Real.sin t / 2) 0 (-1 / √8 - 1 - Real.cos t / 2)

/-- The circle of radius `1 / 2` in the plane `x = 0` through the point `(0, 0, -1/√8 - 1)`,
below it. -/
def handleArc (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Surface.point₃ 0 (-Real.sin t / 2) (-1 / √8 - 1 - (1 - Real.cos t) / 2)

/-- A convex combination of two positive numbers is positive. -/
theorem convexCombination_pos {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    0 < (1 - σ) * a + σ * b := by
  rcases eq_or_lt_of_le h1 with h | h
  · rw [h]
    linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) ha) (mul_nonneg h0 hb.le)

/-- If `sin t = 0` then `cos t` is `1` or `-1`. -/
theorem cos_eq_one_or_neg_one_of_sin_zero {t : ℝ} (h : Real.sin t = 0) :
    Real.cos t = 1 ∨ Real.cos t = -1 := by
  have hcs := Real.cos_sq_add_sin_sq t
  rw [h] at hcs
  have h1 : (Real.cos t - 1) * (Real.cos t + 1) = 0 := by linear_combination hcs
  rcases mul_eq_zero.1 h1 with h2 | h2
  · left; linarith
  · right; linarith

/-- The third coordinate of the meridian where `sin s = 0`. -/
theorem handleMeridian_two_of_sin_eq_zero {s : ℝ} (h : Real.sin s = 0) :
    handleMeridian s 2 = -1 / √8 - 1 ∨ handleMeridian s 2 = -3 / √8 - 1 := by
  rcases cos_eq_one_or_neg_one_of_sin_zero h with hc | hc
  · left
    show -3 * √(5 / 9 - 4 / 9 * Real.cos s) / √8 - 1 = -1 / √8 - 1
    rw [hc, show (5 / 9 - 4 / 9 * 1 : ℝ) = (1 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  · right
    show -3 * √(5 / 9 - 4 / 9 * Real.cos s) / √8 - 1 = -3 / √8 - 1
    rw [hc, show (5 / 9 - 4 / 9 * (-1) : ℝ) = 1 by norm_num, Real.sqrt_one]
    ring

/-- First stage of the deformation for the linking number of the meridian with the push-off of
the longitude: the straight-line path from a pushed ellipse to the small circle `handleCircle`
never meets the meridian. -/
theorem handleMeridian_ne_stage_one {k σ : ℝ} (hk0 : 0 < k) (hk : k < 1 / 64) (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) (s t : ℝ) :
    handleMeridian s ≠ (1 - σ) • Surface.point₃ (-((1 + 16 * k) * Real.sin t)) 0
      (-((1 + 128 * k) * Real.cos t) / √8 - 1) + σ • handleCircle t := by
  intro h
  have h8 := sqrt_eight_bounds
  have h8pos : (0 : ℝ) < √8 := by linarith [h8.1]
  have h0 : (0 : ℝ) = (1 - σ) * (-((1 + 16 * k) * Real.sin t)) + σ * (-Real.sin t / 2) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 : -4 * Real.sin s / √7 = (1 - σ) * 0 + σ * 0 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 : handleMeridian s 2 = (1 - σ) * (-((1 + 128 * k) * Real.cos t) / √8 - 1) +
      σ * (-1 / √8 - 1 - Real.cos t / 2) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  have hst : Real.sin t = 0 := by
    have hpos : 0 < (1 - σ) * (1 + 16 * k) + σ * (1 / 2) :=
      convexCombination_pos (by linarith) (by norm_num) hσ0 hσ1
    have h3 : Real.sin t * ((1 - σ) * (1 + 16 * k) + σ * (1 / 2)) = 0 := by
      linear_combination h0
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 hpos.ne'
  have hss : Real.sin s = 0 := by
    have h7 : (0 : ℝ) < √7 := Real.sqrt_pos.2 (by norm_num)
    have h3 : -4 * Real.sin s / √7 = 0 := by rw [h1]; ring
    rw [div_eq_zero_iff] at h3
    rcases h3 with h3 | h3
    · linarith
    · exact absurd h3 h7.ne'
  have hinv : 0 < 1 / √8 := by positivity
  have e1 : -1 / √8 = -(1 / √8) := by ring
  have e3 : -3 / √8 = -(3 * (1 / √8)) := by ring
  have hlt : 1 / √8 < 1 / 2 := by
    rw [div_lt_div_iff₀ h8pos (by norm_num)]
    linarith [h8.1]
  have hgt : 1 / 4 < 1 / √8 := by
    rw [div_lt_div_iff₀ (by norm_num) h8pos]
    linarith [h8.2]
  rcases cos_eq_one_or_neg_one_of_sin_zero hst with hc | hc
  · rw [hc] at h2
    have e2 : (1 - σ) * (-((1 + 128 * k) * 1) / √8 - 1) + σ * (-1 / √8 - 1 - 1 / 2) =
        -(1 / √8) - 1 - ((1 - σ) * (128 * k * (1 / √8)) + σ / 2) := by ring
    rw [e2] at h2
    have hδ0 : 0 < (1 - σ) * (128 * k * (1 / √8)) + σ / 2 := by
      have h5 := convexCombination_pos (a := 128 * k * (1 / √8)) (b := 1 / 2) (by positivity)
        (by norm_num) hσ0 hσ1
      linarith
    have hδ1 : (1 - σ) * (128 * k * (1 / √8)) + σ / 2 < 2 * (1 / √8) := by
      have hA : 0 < 2 * (1 / √8) - 128 * k * (1 / √8) := by nlinarith
      have h5 := convexCombination_pos hA (b := 2 * (1 / √8) - 1 / 2) (by linarith) hσ0 hσ1
      linarith
    rcases handleMeridian_two_of_sin_eq_zero hss with hm | hm
    · rw [hm, e1] at h2
      linarith
    · rw [hm, e3] at h2
      linarith
  · rw [hc] at h2
    have e2 : (1 - σ) * (-((1 + 128 * k) * -1) / √8 - 1) + σ * (-1 / √8 - 1 - -1 / 2) =
        -1 + ((1 - σ) * ((1 + 128 * k) * (1 / √8)) + σ * (1 / 2 - 1 / √8)) := by ring
    rw [e2] at h2
    have hpos : 0 ≤ (1 - σ) * ((1 + 128 * k) * (1 / √8)) + σ * (1 / 2 - 1 / √8) :=
      (convexCombination_pos (by positivity) (by linarith) hσ0 hσ1).le
    rcases handleMeridian_two_of_sin_eq_zero hss with hm | hm
    · rw [hm, e1] at h2
      linarith
    · rw [hm, e3] at h2
      linarith

/-- Second stage of the deformation: the straight-line path from the meridian to the small
circle `handleArc` never meets the circle `handleCircle`. -/
theorem handleArc_ne_stage_two {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (s t : ℝ) :
    (1 - σ) • handleMeridian s + σ • handleArc s ≠ handleCircle t := by
  intro h
  have h8 := sqrt_eight_bounds
  have h8pos : (0 : ℝ) < √8 := by linarith [h8.1]
  have h7 : (0 : ℝ) < √7 := Real.sqrt_pos.2 (by norm_num)
  have h0 : (1 - σ) * 0 + σ * 0 = -Real.sin t / 2 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 : (1 - σ) * (-4 * Real.sin s / √7) + σ * (-Real.sin s / 2) = 0 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 : (1 - σ) * handleMeridian s 2 + σ * (-1 / √8 - 1 - (1 - Real.cos s) / 2) =
      -1 / √8 - 1 - Real.cos t / 2 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  have hst : Real.sin t = 0 := by linarith
  have hss : Real.sin s = 0 := by
    have hpos : 0 < (1 - σ) * (4 / √7) + σ * (1 / 2) :=
      convexCombination_pos (by positivity) (by norm_num) hσ0 hσ1
    have h3 : Real.sin s * ((1 - σ) * (4 / √7) + σ * (1 / 2)) = 0 := by
      linear_combination -h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 hpos.ne'
  have hinv : 0 < 1 / √8 := by positivity
  have e1 : -1 / √8 = -(1 / √8) := by ring
  have e3 : -3 / √8 = -(3 * (1 / √8)) := by ring
  have hgt : 1 / 4 < 1 / √8 := by
    rw [div_lt_div_iff₀ (by norm_num) h8pos]
    linarith [h8.2]
  have hct : Real.cos t = 1 ∨ Real.cos t = -1 := cos_eq_one_or_neg_one_of_sin_zero hst
  rcases cos_eq_one_or_neg_one_of_sin_zero hss with hc | hc
  · have hm : handleMeridian s 2 = -1 / √8 - 1 := by
      show -3 * √(5 / 9 - 4 / 9 * Real.cos s) / √8 - 1 = -1 / √8 - 1
      rw [hc, show (5 / 9 - 4 / 9 * 1 : ℝ) = (1 / 3) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      ring
    rw [hm, hc] at h2
    rcases hct with hct | hct <;> rw [hct] at h2 <;> nlinarith
  · have hm : handleMeridian s 2 = -3 / √8 - 1 := by
      show -3 * √(5 / 9 - 4 / 9 * Real.cos s) / √8 - 1 = -3 / √8 - 1
      rw [hc, show (5 / 9 - 4 / 9 * (-1) : ℝ) = 1 by norm_num, Real.sqrt_one]
      ring
    rw [hm, hc, e1, e3] at h2
    have hδ : 1 / 2 < (1 - σ) * (2 * (1 / √8)) + σ := by
      have h5 := convexCombination_pos (a := 2 * (1 / √8) - 1 / 2) (b := 1 / 2) (by linarith)
        (by norm_num) hσ0 hσ1
      linarith
    rcases hct with hct | hct <;> rw [hct] at h2 <;> nlinarith

/-- The small circle `handleCircle` is a smooth curve. -/
theorem contDiff_handleCircle : ContDiff ℝ ∞ handleCircle := by
  unfold handleCircle
  exact contDiff_point₃ (Real.contDiff_sin.neg.div_const _) contDiff_const
    (contDiff_const.sub (Real.contDiff_cos.div_const _))

/-- The small circle `handleArc` is a smooth curve. -/
theorem contDiff_handleArc : ContDiff ℝ ∞ handleArc := by
  unfold handleArc
  exact contDiff_point₃ contDiff_const (Real.contDiff_sin.neg.div_const _)
    (contDiff_const.sub ((contDiff_const.sub Real.contDiff_cos).div_const _))

/-- The small circle `handleCircle` is periodic with period `2π`. -/
theorem periodic_handleCircle : Function.Periodic handleCircle (2 * Real.pi) := fun t => by
  simp [handleCircle]

/-- The small circle `handleArc` is periodic with period `2π`. -/
theorem periodic_handleArc : Function.Periodic handleArc (2 * Real.pi) := fun t => by
  simp [handleArc]

/-- The Gauss linking integral of the two small round circles `handleCircle` and `handleArc`,
which form a Hopf link, is `-4π`. -/
theorem linkingIntegral_handleCircle_handleArc :
    linkingIntegral handleCircle handleArc = -(4 * Real.pi) := by
  have E0 := GaussLinking.gaussLinking_hopf_eq
  have E1 := GaussLinking.gaussLinking_cyc (2 * Real.pi)
    (fun s : ℝ => ((Real.cos s, Real.sin s, 0) : ℝ × ℝ × ℝ))
    (fun t : ℝ => ((1 + Real.cos t, 0, Real.sin t) : ℝ × ℝ × ℝ))
  rw [E0] at E1
  simp only [GaussLinking.cyc_apply] at E1
  have E2 := GaussLinking.gaussLinking_reflection (2 * Real.pi)
    (fun s : ℝ => ((Real.sin s, 0, Real.cos s) : ℝ × ℝ × ℝ))
    (fun t : ℝ => ((0, Real.sin t, 1 + Real.cos t) : ℝ × ℝ × ℝ))
  rw [E1] at E2
  simp only [GaussLinking.reflection_apply] at E2
  have hp1 : Function.Periodic (fun s : ℝ => ((-Real.sin s, 0, -Real.cos s) : ℝ × ℝ × ℝ))
      (2 * Real.pi) := fun s => by simp
  have E3 := GaussLinking.gaussLinking_comp_neg_left
    (fun t : ℝ => ((0, Real.sin t, -(1 + Real.cos t)) : ℝ × ℝ × ℝ)) hp1
  simp only [Real.sin_neg, Real.cos_neg, neg_neg] at E3
  rw [E2] at E3
  have hp2 : Function.Periodic (fun t : ℝ => ((0, Real.sin t, -(1 + Real.cos t)) : ℝ × ℝ × ℝ))
      (2 * Real.pi) := fun t => by simp
  have E4 := GaussLinking.gaussLinking_comp_add_right
    (fun s : ℝ => ((-Real.sin s, 0, -Real.cos s) : ℝ × ℝ × ℝ)) hp2 Real.pi
  simp only [Real.sin_add_pi, Real.cos_add_pi] at E4
  have E5 := GaussLinking.gaussLinking_const_smul (k := 1 / 2) (by norm_num) (2 * Real.pi)
    (fun s : ℝ => ((-Real.sin s, 0, -Real.cos s) : ℝ × ℝ × ℝ))
    (fun t : ℝ => ((0, -Real.sin t, -(1 + -Real.cos t)) : ℝ × ℝ × ℝ))
  have E6 := GaussLinking.gaussLinking_add_const (2 * Real.pi)
    (fun s : ℝ => (1 / 2 : ℝ) • ((-Real.sin s, 0, -Real.cos s) : ℝ × ℝ × ℝ))
    (fun t : ℝ => (1 / 2 : ℝ) • ((0, -Real.sin t, -(1 + -Real.cos t)) : ℝ × ℝ × ℝ))
    ((0, 0, -1 / √8 - 1) : ℝ × ℝ × ℝ)
  have e1 : (fun s : ℝ => coords3 (handleCircle s)) = fun s : ℝ =>
      (1 / 2 : ℝ) • ((-Real.sin s, 0, -Real.cos s) : ℝ × ℝ × ℝ) + (0, 0, -1 / √8 - 1) := by
    funext s
    rw [coords3_apply]
    simp only [handleCircle, Surface.point₃_zero, Surface.point₃_one, Surface.point₃_two,
      Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  have e2 : (fun t : ℝ => coords3 (handleArc t)) = fun t : ℝ =>
      (1 / 2 : ℝ) • ((0, -Real.sin t, -(1 + -Real.cos t)) : ℝ × ℝ × ℝ) + (0, 0, -1 / √8 - 1) := by
    funext t
    rw [coords3_apply]
    simp only [handleArc, Surface.point₃_zero, Surface.point₃_one, Surface.point₃_two,
      Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring⟩
  unfold linkingIntegral
  rw [e1, e2, E6, E5, E4]
  linarith

/-- The Gauss linking integral of the meridian with the push-off of the longitude is `-4π`, for
push-off distances below `1 / 4`: the linking number is `-1`. -/
theorem linkingIntegral_handleMeridian_handleLongitude {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 4) :
    linkingIntegral handleMeridian
      (fun t => handleLongitude t + ε • handleNormal (handleLongitude t)) = -(4 * Real.pi) := by
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hσ1 : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hσ2 : ContDiff ℝ 2 fun p : ℝ × ℝ => 1 - Real.smoothTransition p.1 :=
    contDiff_const.sub hσ1
  have hm : ContDiff ℝ 2 fun p : ℝ × ℝ => handleMeridian p.2 :=
    (contDiff_handleMeridian.of_le ENat.LEInfty.out).comp contDiff_snd
  have hl : ContDiff ℝ 2 fun p : ℝ × ℝ => handleLongitude p.2 :=
    (contDiff_handleLongitude.of_le ENat.LEInfty.out).comp contDiff_snd
  have hc : ContDiff ℝ 2 fun p : ℝ × ℝ => handleCircle p.2 :=
    (contDiff_handleCircle.of_le ENat.LEInfty.out).comp contDiff_snd
  have ha : ContDiff ℝ 2 fun p : ℝ × ℝ => handleArc p.2 :=
    (contDiff_handleArc.of_le ENat.LEInfty.out).comp contDiff_snd
  have hpush : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      handleLongitude p.2 + ε • handleNormal (handleLongitude p.2) :=
    hl.add (((contDiff_handleNormal.of_le ENat.LEInfty.out).comp hl).const_smul ε)
  have k1 := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => handleMeridian s)
    (g₂ := fun u t => (1 - Real.smoothTransition u) •
      (handleLongitude t + ε • handleNormal (handleLongitude t)) +
      Real.smoothTransition u • handleCircle t) hm ((hσ2.smul hpush).add (hσ1.smul hc))
    (fun _ => periodic_handleMeridian)
    (fun u t => by
      simp only [periodic_handleLongitude t, periodic_handleCircle t])
    (fun u s t => by
      rw [handleLongitude_add_smul]
      have hR := le_handleRadicand_handleLongitude t
      have hsq : (16 : ℝ) ≤ √(handleRadicand (handleLongitude t)) := by
        rw [show (16 : ℝ) = √256 by
          rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hR
      have hk0 : 0 < ε / √(handleRadicand (handleLongitude t)) := div_pos h0 (by linarith)
      have hk : ε / √(handleRadicand (handleLongitude t)) < 1 / 64 := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      exact handleMeridian_ne_stage_one hk0 hk (hσ u).1 (hσ u).2 s t) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_smul,
    zero_smul, add_zero, sub_self, zero_add] at k1
  have k2 := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s => (1 - Real.smoothTransition u) • handleMeridian s +
      Real.smoothTransition u • handleArc s)
    (g₂ := fun _ t => handleCircle t) ((hσ2.smul hm).add (hσ1.smul ha)) hc
    (fun u s => by
      simp only [periodic_handleMeridian s, periodic_handleArc s])
    (fun _ => periodic_handleCircle)
    (fun u s t => handleArc_ne_stage_two (hσ u).1 (hσ u).2 s t) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_smul,
    zero_smul, add_zero, sub_self, zero_add] at k2
  have hne : ∀ s t, handleArc s ≠ handleCircle t := fun s t => by
    have h := handleArc_ne_stage_two (σ := 1) zero_le_one le_rfl s t
    simpa using h
  rw [k1, k2, linkingIntegral_symm (contDiff_handleArc.of_le (by simp))
    (contDiff_handleCircle.of_le (by simp)) hne]
  exact linkingIntegral_handleCircle_handleArc

/-- The Seifert form of the torus with one hole for the normal field `handleNormal`, in the
basis of the longitude and the meridian: the two curves are smooth, their classes form a basis
of the first homology, and for all small positive `ε` the linking number of the `i`-th curve
with the push-off of the `j`-th curve is the entry `i j` of the matrix with rows `0, 0` and
`-1, 0`. -/
theorem exists_seifertForm_handleSurface :
    ∃ (x₀ : handleSurface) (b : Module.Basis (Fin 2) ℤ
        (Additive (Abelianization (FundamentalGroup handleSurface x₀)))),
      (∀ i, ContDiff ℝ ∞ fun t : ℝ =>
        (handleBasisLoop i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ i, ∃ g : FundamentalGroup handleSurface x₀,
        FundamentalGroup.RepresentsLoop g (handleBasisLoop i) ∧
          b i = Additive.ofMul (Abelianization.of g)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, (!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j =
        curveLinkingNumber (fun t => (handleBasisLoop i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (fun t => (handleBasisLoop j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
            ε • handleNormal (handleBasisLoop j (Circle.exp t))) := by
  obtain ⟨x₀, b, hb⟩ := exists_basis_handleSurface
  refine ⟨x₀, b, fun i => ?_, hb, ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, handleBasisLoop_zero_exp]
      exact contDiff_handleLongitude
    · simp only [Fin.mk_one, handleBasisLoop_one_exp]
      exact contDiff_handleMeridian
  · filter_upwards [eventually_linkingIntegral_handleLongitude_handleMeridian,
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ε h3 hε i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, handleBasisLoop_zero_exp]
      exact (Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 0)
        (by rw [linkingIntegral_handleLongitude_pushOff]; simp)).symm
    · simp only [Fin.zero_eta, Fin.mk_one, handleBasisLoop_zero_exp, handleBasisLoop_one_exp]
      exact (Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 0)
        (by rw [h3]; simp)).symm
    · simp only [Fin.zero_eta, Fin.mk_one, handleBasisLoop_zero_exp, handleBasisLoop_one_exp]
      exact (Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := -1)
        (by rw [linkingIntegral_handleMeridian_handleLongitude hε.1 hε.2]; push_cast; ring)).symm
    · simp only [Fin.mk_one, handleBasisLoop_one_exp]
      exact (Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 0)
        (by rw [linkingIntegral_handleMeridian_pushOff]; simp)).symm

end Knot
