/-
A tubular neighbourhood of a round circle of Euclidean 3-space whose parallels are the vertical
push-offs of the circle.
-/
import Canon.Knot.Tube
import Canon.Knot.Sphere
import Canon.Manifold3.OrientedSurgery
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Knot.ExpTube
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold3.SolidTorusOrientation

/-!
# The vertical tube of the round circle of the cube

The horizontal circle of radius `1/4` around the centre `(1/2, 1/2, 1/2)` of the unit cube is the
core of the map

`(t, a + b i) ↦ (1/2 + e^b cos t / 4, 1/2 + e^b sin t / 4, 1/2 + a)`

of `ℝ × ℂ` into `ℝ³`: the real part of the disc coordinate is the height above the plane of the
circle, and the imaginary part is the logarithm of the distance to the axis, in units of the
radius.  The map is smooth, `2π`-periodic in `t`, injective modulo the period, and its
differential has determinant `e^{2b} / 16` in the bases `(1, 0)`, `(0, 1)`, `(0, i)` and
`e₀`, `e₁`, `e₂`.  So it is a tubular neighbourhood of the circle which preserves orientation;
the parallel `t ↦ (t, c)` of a real number `c` is the circle pushed up by `c`.

## Main definitions and results

* `Knot.VerticalTube.tubeFun`: the map.
* `Knot.VerticalTube.circle`: the circle, as a knot of `ℝ³`.
* `Knot.VerticalTube.tube`: the tubular neighbourhood.
* `Knot.VerticalTube.preservesOrientation_tube`: it preserves orientation.
* `Knot.VerticalTube.preservesOrientation_toSphere`: so does its image in the 3-sphere under the
  inverse stereographic projection.

This file contains lemmas and the auxiliary maps they are about.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

namespace VerticalTube

/-- The vertical tube of the round circle of the cube:
`(t, a + b i) ↦ (1/2 + e^b cos t / 4, 1/2 + e^b sin t / 4, 1/2 + a)`. -/
def tubeFun (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / 2 + 1 / 4 * (Real.exp p.2.im * Real.cos p.1),
    1 / 2 + 1 / 4 * (Real.exp p.2.im * Real.sin p.1), 1 / 2 + p.2.re]

theorem tubeFun_apply_zero (p : ℝ × ℂ) :
    tubeFun p 0 = 1 / 2 + 1 / 4 * (Real.exp p.2.im * Real.cos p.1) := rfl

theorem tubeFun_apply_one (p : ℝ × ℂ) :
    tubeFun p 1 = 1 / 2 + 1 / 4 * (Real.exp p.2.im * Real.sin p.1) := rfl

theorem tubeFun_apply_two (p : ℝ × ℂ) : tubeFun p 2 = 1 / 2 + p.2.re := rfl

/-- The vertical tube is smooth. -/
theorem contDiff_tubeFun : ContDiff ℝ ∞ tubeFun := by
  rw [contDiff_euclidean]
  intro i
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul
      ((Real.contDiff_exp.comp him).mul (Real.contDiff_cos.comp contDiff_fst)))
  · exact contDiff_const.add (contDiff_const.mul
      ((Real.contDiff_exp.comp him).mul (Real.contDiff_sin.comp contDiff_fst)))
  · exact contDiff_const.add hre

/-- The vertical tube has period `2π` in the circle variable. -/
theorem tubeFun_add_two_pi (t : ℝ) (w : ℂ) : tubeFun (t + 2 * Real.pi, w) = tubeFun (t, w) := by
  simp only [tubeFun, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The vertical tube is the exponential tube of the unit circle, with the two coordinates of the
disc exchanged, scaled by `1/4` in the horizontal directions and moved to the centre of the
cube. -/
theorem tubeFun_eq (p : ℝ × ℂ) :
    tubeFun p = !₂[1 / 2 + 1 / 4 * ExpTube.tubeFun (p.1, ⟨p.2.im, p.2.re⟩) 0,
      1 / 2 + 1 / 4 * ExpTube.tubeFun (p.1, ⟨p.2.im, p.2.re⟩) 1,
      1 / 2 + ExpTube.tubeFun (p.1, ⟨p.2.im, p.2.re⟩) 2] := rfl

/-- Two points of `ℝ × ℂ` with the same image under the vertical tube have the same disc
coordinate, and their circle coordinates differ by a multiple of `2π`. -/
theorem tubeFun_injective {p q : ℝ × ℂ} (h : tubeFun p = tubeFun q) :
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) := by
  have h0 : tubeFun p 0 = tubeFun q 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : tubeFun p 1 = tubeFun q 1 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : tubeFun p 2 = tubeFun q 2 := congrFun (congrArg WithLp.ofLp h) 2
  rw [tubeFun_apply_zero, tubeFun_apply_zero] at h0
  rw [tubeFun_apply_one, tubeFun_apply_one] at h1
  rw [tubeFun_apply_two, tubeFun_apply_two] at h2
  have he : ExpTube.tubeFun (p.1, ⟨p.2.im, p.2.re⟩) = ExpTube.tubeFun (q.1, ⟨q.2.im, q.2.re⟩) := by
    ext i
    fin_cases i
    · show Real.exp p.2.im * Real.cos p.1 = Real.exp q.2.im * Real.cos q.1
      linarith
    · show Real.exp p.2.im * Real.sin p.1 = Real.exp q.2.im * Real.sin q.1
      linarith
    · show p.2.re = q.2.re
      linarith
  obtain ⟨hw, hk⟩ := ExpTube.tubeFun_injective he
  have hw1 : p.2.im = q.2.im := congrArg Complex.re hw
  have hw2 : p.2.re = q.2.re := congrArg Complex.im hw
  exact ⟨Complex.ext hw2 hw1, hk⟩

/-- The derivative of the vertical tube along the line through `p` with direction `v`. -/
theorem hasDerivAt_tubeFun_line (p v : ℝ × ℂ) :
    HasDerivAt (fun s : ℝ => tubeFun (p + s • v))
      !₂[1 / 4 * (Real.exp p.2.im * (v.2.im * Real.cos p.1 - v.1 * Real.sin p.1)),
        1 / 4 * (Real.exp p.2.im * (v.2.im * Real.sin p.1 + v.1 * Real.cos p.1)), v.2.re] 0 := by
  have ht : HasDerivAt (fun s : ℝ => (p + s • v).1) v.1 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
    simpa using h
  have hre : HasDerivAt (fun s : ℝ => (p + s • v).2.re) v.2.re 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const v.2.re).const_add p.2.re
    simpa using h
  have him : HasDerivAt (fun s : ℝ => (p + s • v).2.im) v.2.im 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const v.2.im).const_add p.2.im
    simpa using h
  rw [hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · have h := ((him.exp.mul ht.cos).const_mul (1 / 4 : ℝ)).const_add (1 / 2 : ℝ)
    simp only [zero_smul, add_zero] at h
    have e : 1 / 4 * (Real.exp p.2.im * v.2.im * Real.cos p.1 +
        Real.exp p.2.im * (-Real.sin p.1 * v.1)) =
        1 / 4 * (Real.exp p.2.im * (v.2.im * Real.cos p.1 - v.1 * Real.sin p.1)) := by ring
    rw [e] at h
    exact h
  · have h := ((him.exp.mul ht.sin).const_mul (1 / 4 : ℝ)).const_add (1 / 2 : ℝ)
    simp only [zero_smul, add_zero] at h
    have e : 1 / 4 * (Real.exp p.2.im * v.2.im * Real.sin p.1 +
        Real.exp p.2.im * (Real.cos p.1 * v.1)) =
        1 / 4 * (Real.exp p.2.im * (v.2.im * Real.sin p.1 + v.1 * Real.cos p.1)) := by ring
    rw [e] at h
    exact h
  · exact hre.const_add (1 / 2 : ℝ)

/-- The derivative of the vertical tube at `p`, applied to the vector `v`. -/
theorem fderiv_tubeFun_apply (p v : ℝ × ℂ) :
    fderiv ℝ tubeFun p v =
      !₂[1 / 4 * (Real.exp p.2.im * (v.2.im * Real.cos p.1 - v.1 * Real.sin p.1)),
        1 / 4 * (Real.exp p.2.im * (v.2.im * Real.sin p.1 + v.1 * Real.cos p.1)), v.2.re] := by
  have hd : HasFDerivAt tubeFun (fderiv ℝ tubeFun p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (contDiff_tubeFun.differentiable (by simp) p).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    simpa using h
  have hcomp : HasDerivAt (fun s : ℝ => tubeFun (p + s • v)) (fderiv ℝ tubeFun p v) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => p + s • v) (0 : ℝ) hd hline
  exact hcomp.unique (hasDerivAt_tubeFun_line p v)

/-- The determinant of the derivative of the vertical tube, in the bases `(1, 0)`, `(0, 1)`,
`(0, i)` of `ℝ × ℂ` and `e₀`, `e₁`, `e₂` of `ℝ³`, is `e^{2b} / 16` at the point `(t, a + b i)`. -/
theorem det_fderiv_tubeFun (p : ℝ × ℂ) :
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i : Fin 3 =>
      fderiv ℝ tubeFun p (Manifold3.realComplexBasis i)) = Real.exp p.2.im ^ 2 / 16 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, fderiv_tubeFun_apply]
  simp
  linear_combination (Real.exp p.2.im ^ 2 / 16) * Real.cos_sq_add_sin_sq p.1

/-- The derivative of the vertical tube is injective at every point. -/
theorem fderiv_tubeFun_injective (p : ℝ × ℂ) : Function.Injective (fderiv ℝ tubeFun p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_tubeFun_apply] at hv
  have h0 : 1 / 4 * (Real.exp p.2.im * (v.2.im * Real.cos p.1 - v.1 * Real.sin p.1)) = 0 :=
    congrFun (congrArg WithLp.ofLp hv) 0
  have h1 : 1 / 4 * (Real.exp p.2.im * (v.2.im * Real.sin p.1 + v.1 * Real.cos p.1)) = 0 :=
    congrFun (congrArg WithLp.ofLp hv) 1
  have h2 : v.2.re = 0 := congrFun (congrArg WithLp.ofLp hv) 2
  have h0' := (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (by norm_num))).resolve_left
    (Real.exp_pos _).ne'
  have h1' := (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (by norm_num))).resolve_left
    (Real.exp_pos _).ne'
  have him : v.2.im = 0 := by
    linear_combination Real.cos p.1 * h0' + Real.sin p.1 * h1' -
      v.2.im * Real.cos_sq_add_sin_sq p.1
  have h1v : v.1 = 0 := by
    linear_combination Real.cos p.1 * h1' - Real.sin p.1 * h0' -
      v.1 * Real.cos_sq_add_sin_sq p.1
  exact Prod.ext h1v (Complex.ext h2 him)

/-- The core of the vertical tube: the horizontal circle of radius `1/4` around the centre of the
cube, with period `2π`. -/
def circleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := tubeFun (t, 0)

theorem circleCurve_apply (t : ℝ) :
    circleCurve t = !₂[1 / 2 + 1 / 4 * Real.cos t, 1 / 2 + 1 / 4 * Real.sin t, 1 / 2] := by
  simp [circleCurve, tubeFun]

/-- The velocity of the circle is the derivative of the tube in the direction of the circle. -/
theorem hasDerivAt_circleCurve (t : ℝ) :
    HasDerivAt circleCurve (fderiv ℝ tubeFun (t, 0) (1, 0)) t := by
  have hd : HasFDerivAt tubeFun (fderiv ℝ tubeFun (t, 0)) (t, 0) :=
    (contDiff_tubeFun.differentiable (by simp) (t, 0)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℂ)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ))
  exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s, 0) : ℝ × ℂ)) t hd hline

/-- The round circle of the cube, as a knot of `ℝ³`. -/
def circle : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => circleCurve)
    (fun _ => contDiff_tubeFun.comp (contDiff_id.prodMk contDiff_const))
    (fun _ t => tubeFun_add_two_pi t 0)
    (fun _ t => by
      rw [(hasDerivAt_circleCurve t).deriv]
      intro h
      have h1 := fderiv_tubeFun_injective (t, 0) (h.trans (map_zero _).symm)
      exact one_ne_zero (congrArg Prod.fst h1))
    (fun i j _ _ h => ⟨Subsingleton.elim i j, (tubeFun_injective h).2⟩)

/-- The vertical tube of the round circle of the cube: a tubular neighbourhood whose parallels
are the vertical push-offs of the circle. -/
def tube : Tube circle where
  toFun _ := tubeFun
  contMDiff' _ := Tube.contMDiff_of_contDiff contDiff_tubeFun
  periodic' _ t w := tubeFun_add_two_pi t w
  mfderiv_injective' _ p := by
    rw [Tube.mfderiv_eq_fderiv_of_euclidean]
    exact fderiv_tubeFun_injective p
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, tubeFun_injective h⟩
  core' _ _ := rfl

@[simp] theorem tube_apply (i : Fin 1) (p : ℝ × ℂ) : tube i p = tubeFun p := rfl

/-- The vertical tube preserves orientation at every point. -/
theorem preservesAt_tubeFun (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.euclidean 3) tubeFun p := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    Manifold3.finrank_real_prod_complex (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    (Manifold3.realComplexBasis : Module.Basis (Fin 3) ℝ (ℝ × ℂ))
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis :
      Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) ?_ ?_ ?_
  · exact Manifold3.stdOrientationRealComplex_eq
  · exact (Module.Basis.orientation_reindex ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).symm
  · rw [mfderiv_eq_fderiv]
    refine lt_of_lt_of_eq ?_ (det_fderiv_tubeFun p).symm
    have := Real.exp_pos p.2.im
    positivity

/-- The vertical tube preserves orientation, for the standard orientation of `ℝ³`. -/
theorem preservesOrientation_tube : tube.PreservesOrientation (Manifold.Orientation.euclidean 3) :=
  fun _ p => preservesAt_tubeFun p

/-- The image of the vertical tube in the 3-sphere, under the inverse stereographic projection,
preserves orientation, for the standard orientation of the 3-sphere. -/
theorem preservesOrientation_toSphere :
    tube.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) := fun _ p =>
  Manifold.Orientation.PreservesAt.comp (f := tubeFun) (g := stereoInv)
    (preserves_stereoInv (tubeFun p)) (preservesAt_tubeFun p)
    (contMDiff_stereoInv.mdifferentiableAt (by simp))
    ((contDiff_tubeFun.contMDiff (n := ∞)).mdifferentiableAt (by simp))

end VerticalTube

end Knot
