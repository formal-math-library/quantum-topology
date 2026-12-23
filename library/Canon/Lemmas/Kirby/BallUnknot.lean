/-
A round circle far from the great circle of the 3-sphere, and the knot in a ball of `S¹ × S²`
that it becomes under surgery on the great circle.
-/
import Canon.Lemmas.Kirby.HopfSurgery
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.Knot.ExpTube
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.Stereographic

/-!
# An unknot in a ball of `S¹ × S²`

Surgery with framing `0` on the great circle of the 3-sphere gives `S¹ × S²`.  A small round
circle far from the great circle becomes a knot in a ball of `S¹ × S²`; this file builds the
surgery presentation.

The circle is the image in the sphere of the round circle of radius `1` with centre `(6, 0, 0)`
of `ℝ³`, with the exponential tube of radius `1 / 2` around it (`Kirby.farTube`).  Together with
the great circle and the first, untwisted solid torus of the Hopf tube it forms a trivial link of
two components with a tube (`Kirby.farPair`, `Kirby.farPairTube`): the solid torus of the great
circle lies in the region `|w|² < 2 |z|²` of the sphere, and the image of the far tube in the
region `2 |z|² ≤ |w|²`.

## Main results

* `Kirby.isotopic_unlink_two_farPair`: the link is isotopic to the trivial link with two
  components.
* `Kirby.sphereLinkingNumber_corePair_farPairTube_zero`,
  `Kirby.sphereLinkingNumber_corePair_farPairTube_one`: both solid tori are untwisted.
* `Kirby.exists_surgery_circle_prod_sphere_farTube`: for every oriented 3-manifold `(M, o)`
  diffeomorphic to `S¹ × S²`, surgery along the solid torus of the great circle gives `(M, o)`,
  and the far tube becomes a tube of a knot of `M` inside an open ball.
-/

open scoped Manifold ContDiff
open Metric Set Knot.SphereTube

noncomputable section

namespace Kirby

open Manifold3.UnknotSurgery Surgery.Unknot

/-- The round circle of radius `1` with centre `(6, 0, 0)` in the plane `z = 0` of `ℝ³`, a knot:
the third component of the trivial link with three components. -/
def farCircle : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  (Knot.unlink 3).sublink ⟨fun _ => 2, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The far circle is the round circle with centre `(6, 0, 0)` of the plane `z = 0`. -/
theorem farCircle_apply (t : ℝ) : farCircle 0 t = Knot.xyCircle 6 t := by
  show Knot.unlinkCurve ((2 : Fin 3) : ℕ) t = _
  rw [Knot.unlinkCurve_eq_xyCircle]
  norm_num

/-- The differential of the translated exponential tube is invertible. -/
theorem exists_equiv_fderiv_shiftFun (c : ℝ) (p : ℝ × ℂ) :
    ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (Knot.ExpTube.shiftFun c) p := by
  have h : fderiv ℝ (Knot.ExpTube.shiftFun c) p = fderiv ℝ Knot.ExpTube.tubeFun p :=
    fderiv_add_const _
  have hinj : Function.Injective
      (fderiv ℝ (Knot.ExpTube.shiftFun c) p : ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rw [h]
    exact Knot.ExpTube.fderiv_tubeFun_injective p
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  exact ⟨(LinearMap.linearEquivOfInjective _ hinj hfin).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun p => rfl⟩

/-- The exponential tube of radius `1 / 2` of the round circle with centre `(6, 0, 0)`. -/
def farTube : Knot.Tube farCircle :=
  Knot.Tube.ofThin farCircle (fun _ => Knot.ExpTube.shiftFun 6)
    (fun _ => Knot.ExpTube.contDiff_shiftFun 6) (fun _ => Knot.ExpTube.shiftFun_add_two_pi 6)
    (fun i t => by
      rw [Fin.fin_one_eq_zero i, farCircle_apply]
      exact Knot.ExpTube.shiftFun_zero 6 t)
    (ε := 1 / 2) (by norm_num) (fun _ t z _ => exists_equiv_fderiv_shiftFun 6 (t, z))
    (fun i j s t z z' _ _ h =>
      ⟨Subsingleton.elim _ _, Knot.ExpTube.shiftFun_injective h⟩)

/-- The points of the far tube: the translated exponential tube on the disc of radius `1 / 2`,
reparametrized by `ℂ`. -/
theorem farTube_apply (p : ℝ × ℂ) :
    farTube 0 p =
      Knot.ExpTube.shiftFun 6 (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) p.2) :=
  rfl

/-- The first coordinate of the points of the far tube is larger than `4`. -/
theorem four_lt_farTube_apply_zero (i : Fin 1) (p : ℝ × ℂ) : 4 < farTube i p 0 := by
  rw [Fin.fin_one_eq_zero i, farTube_apply]
  set v := OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) p.2 with hv
  have hvn : ‖v‖ < 1 / 2 := norm_univBall_lt (by norm_num) p.2
  have hre : v.re < 1 / 2 := lt_of_le_of_lt (Complex.re_le_norm v) hvn
  have hhalf : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hexp : Real.exp v.re < 2 := by
    have h1 : Real.exp v.re < Real.exp (1 / 2) := Real.exp_lt_exp.2 hre
    nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_three]
  have h0 : Knot.ExpTube.shiftFun 6 (p.1, v) 0 = Real.exp v.re * Real.cos p.1 + 6 := rfl
  rw [h0]
  nlinarith [Real.neg_one_le_cos p.1, Real.exp_pos v.re]

/-- The image under the inverse stereographic projection of a point of `ℝ³` whose first
coordinate is larger than `4` lies in the region `2 |z|² ≤ |w|²` of the sphere, and its last
coordinate is positive. -/
theorem two_mul_le_of_four_lt {x : EuclideanSpace ℝ (Fin 3)} (hx : 4 < x 0) :
    2 * ‖zCoord (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ≤
        ‖wCoord (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ∧
      0 < (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 := by
  have hN := Knot.norm_sq_eq_sum_three x
  have h16 : 16 < ‖x‖ ^ 2 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have h0 : (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 0 = 2 * x 0 / (‖x‖ ^ 2 + 1) := by
    rw [Knot.stereoInv_apply]
    rfl
  have h1 : (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 1 = 2 * x 1 / (‖x‖ ^ 2 + 1) := by
    rw [Knot.stereoInv_apply]
    rfl
  have h2 : (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 2 = 2 * x 2 / (‖x‖ ^ 2 + 1) := by
    rw [Knot.stereoInv_apply]
    rfl
  have h3 : (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 = (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
    rw [Knot.stereoInv_apply]
    rfl
  refine ⟨?_, ?_⟩
  · rw [Complex.sq_norm, Complex.sq_norm]
    simp only [zCoord, wCoord, Complex.normSq_mk]
    rw [h0, h1, h2, h3, ← sub_nonneg]
    have key : (2 * x 2 / (‖x‖ ^ 2 + 1)) * (2 * x 2 / (‖x‖ ^ 2 + 1)) +
        ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1)) * ((‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1)) -
        2 * ((2 * x 0 / (‖x‖ ^ 2 + 1)) * (2 * x 0 / (‖x‖ ^ 2 + 1)) +
          (2 * x 1 / (‖x‖ ^ 2 + 1)) * (2 * x 1 / (‖x‖ ^ 2 + 1))) =
        (4 * x 2 ^ 2 + (‖x‖ ^ 2 - 1) ^ 2 - 8 * (x 0 ^ 2 + x 1 ^ 2)) / (‖x‖ ^ 2 + 1) ^ 2 := by
      field_simp
      ring
    rw [key]
    refine div_nonneg ?_ (by positivity)
    nlinarith [sq_nonneg (x 2)]
  · rw [h3]
    exact div_pos (by linarith) hpos

/-- The points of the first solid torus of the Hopf tube lie in the region `|w|² < 2 |z|²` of the
sphere. -/
theorem norm_wCoord_hopfTube_zero_lt (k : ℤ) (p : ℝ × ℂ) :
    ‖wCoord (hopfTube k 0 p : EuclideanSpace ℝ (Fin 4))‖ ^ 2 <
      2 * ‖zCoord (hopfTube k 0 p : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
  change ‖wCoord (hopfTubeFun k 0 p)‖ ^ 2 < 2 * ‖zCoord (hopfTubeFun k 0 p)‖ ^ 2
  rw [hopfTubeFun_zero, norm_wCoord_tubeFun, norm_zCoord_tubeFun]
  set v := OpenPartialHomeomorph.univBall (0 : ℂ) (√2) p.2 with hv
  have hvn : ‖v‖ < √2 := norm_univBall_lt sqrt_two_pos' p.2
  have hpos : 0 < (rho (p.1, v))⁻¹ := inv_pos.2 (rho_pos _)
  have hv2 : ‖v‖ ^ 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2, norm_nonneg v]
  have h : ((rho (p.1, v))⁻¹ * ‖v‖) ^ 2 = (rho (p.1, v))⁻¹ ^ 2 * ‖v‖ ^ 2 := by ring
  rw [h]
  nlinarith [sq_pos_of_pos hpos]

/-- The image of the far tube in the 3-sphere misses the first solid torus of the Hopf tube. -/
theorem hopfTube_zero_ne_stereoInv_farTube (k : ℤ) (p q : ℝ × ℂ) :
    hopfTube k 0 p ≠ Knot.stereoInv (farTube 0 q) := by
  intro h
  have h1 := norm_wCoord_hopfTube_zero_lt k p
  rw [h] at h1
  exact absurd h1 (not_lt.2 (two_mul_le_of_four_lt (four_lt_farTube_apply_zero 0 q)).1)

/-- The image in the 3-sphere of a point of `ℝ³` whose first coordinate is larger than `4` lies
off the great circle. -/
theorem stereoInv_mem_complement_of_four_lt {x : EuclideanSpace ℝ (Fin 3)} (hx : 4 < x 0) :
    Knot.stereoInv x ∈ greatCircle.complement := by
  rw [mem_complement_greatCircle]
  intro h
  have h3 : (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := congrArg Complex.im h
  have := (two_mul_le_of_four_lt hx).2
  linarith

/-- The chart of the complement of the great circle sends the image of a point of `ℝ³` whose
first coordinate is larger than `4` to a point whose circle coordinate is not `1`. -/
theorem complChart_stereoInv_fst_ne_one {x : EuclideanSpace ℝ (Fin 3)} (hx : 4 < x 0)
    (h : Knot.stereoInv x ∈ greatCircle.complement) :
    (complChart ⟨Knot.stereoInv x, h⟩).1 ≠ 1 := by
  intro h1
  have him : ((complChart ⟨Knot.stereoInv x, h⟩).1 : ℂ).im = 0 := by
    rw [h1]
    simp
  change (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 /
    rad (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) = 0 at him
  have h3 := (two_mul_le_of_four_lt hx).2
  have hr : 0 < rad (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
    unfold rad
    exact Real.sqrt_pos.2 (by positivity)
  exact absurd him (div_pos h3 hr).ne'

/-- The great circle of the 3-sphere together with the image of the round circle with centre
`(6, 0, 0)`: the images of the first and the third component of the trivial link with three
components of `ℝ³`. -/
def farPair : Knot.Link (𝓡 3) S3 2 :=
  ((Knot.unlink 3).sublink ⟨![0, 2], by decide⟩).toSphere

/-- The tube of the link `farPair` whose first solid torus is the first, untwisted solid torus of
the Hopf tube, around the great circle, and whose second solid torus is the image of the far
tube. -/
def farPairTube : Knot.Tube farPair where
  toFun i := if i = 0 then hopfTube 0 0 else farTube.toSphere 0
  contMDiff' i := by
    split_ifs
    · exact (hopfTube 0).contMDiff 0
    · exact farTube.toSphere.contMDiff 0
  periodic' i t w := by
    split_ifs
    · exact (hopfTube 0).periodic 0 t w
    · exact farTube.toSphere.periodic 0 t w
  mfderiv_injective' i p := by
    by_cases hi : i = 0
    · have h : (if i = 0 then hopfTube 0 0 else farTube.toSphere 0) = hopfTube 0 0 := if_pos hi
      rw [h]
      exact (hopfTube 0).mfderiv_injective 0 p
    · have h : (if i = 0 then hopfTube 0 0 else farTube.toSphere 0) = farTube.toSphere 0 :=
        if_neg hi
      rw [h]
      exact farTube.toSphere.mfderiv_injective 0 p
  injective' i j s t w w' h := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · rw [if_pos hi, if_pos hj] at h
      exact ⟨hi.trans hj.symm, ((hopfTube 0).injective h).2⟩
    · rw [if_pos hi, if_neg hj] at h
      exact absurd h (hopfTube_zero_ne_stereoInv_farTube 0 _ _)
    · rw [if_neg hi, if_pos hj] at h
      exact absurd h.symm (hopfTube_zero_ne_stereoInv_farTube 0 _ _)
    · rw [if_neg hi, if_neg hj] at h
      refine ⟨?_, (farTube.toSphere.injective h).2⟩
      omega
  core' i t := by
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl, (hopfTube 0).core, complexHopf_zero, greatCircle_eq_unlink_one_toSphere]
      rfl
    · have h1 : i = 1 := by omega
      subst h1
      rw [if_neg hi]
      exact farTube.toSphere.core 0 t

/-- The link `farPair` is a trivial link: it is isotopic to the image in the 3-sphere of the
trivial link with two components. -/
theorem isotopic_unlink_two_farPair : (Knot.unlink 2).toSphere.IsotopicB farPair :=
  (Knot.Link.isotopic_of_xyCircle (Knot.unlink 2)
    ((Knot.unlink 3).sublink ⟨![0, 2], by decide⟩) (fun i => 3 * ((i : ℕ) : ℝ)) ![0, 6]
    (fun i t => rfl)
    (Fin.forall_fin_two.2 ⟨fun t => by
      show Knot.unlinkCurve ((0 : Fin 3) : ℕ) t = _
      rw [Knot.unlinkCurve_eq_xyCircle]
      norm_num, fun t => by
      show Knot.unlinkCurve ((2 : Fin 3) : ℕ) t = _
      rw [Knot.unlinkCurve_eq_xyCircle]
      norm_num⟩)).toSphere

/-- The first solid torus of the tube `farPairTube` is untwisted: the great circle and its
parallel have linking number `0`. -/
theorem sphereLinkingNumber_corePair_farPairTube_zero :
    (farPairTube.corePair 0).sphereLinkingNumber 0 1 = 0 := by
  have h : farPairTube.corePair 0 = (hopfTube 0).corePair 0 := Knot.Link.ext fun j t => rfl
  rw [h, corePair_hopfTube, Knot.SphereTube.sphereLinkingNumber_corePair_tube]

/-- The image of `1` under the standard diffeomorphism of `ℂ` onto the disc of radius `1 / 2` has
positive real part. -/
theorem re_univBall_half_one_pos :
    0 < (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) 1).re := by
  have h : (0 : ℝ) < 1 / 2 := by norm_num
  have e : OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) 1 =
      (OpenPartialHomeomorph.unitBallBall (0 : ℂ) (1 / 2) h)
        (OpenPartialHomeomorph.univUnitBall (1 : ℂ)) := by
    unfold OpenPartialHomeomorph.univBall
    rw [dif_pos h]
    rfl
  rw [e, OpenPartialHomeomorph.unitBallBall_apply, OpenPartialHomeomorph.univUnitBall_apply]
  simp only [norm_one, one_pow, vadd_eq_add, add_zero, Complex.real_smul, mul_one,
    Complex.re_ofReal_mul, Complex.ofReal_re]
  positivity

/-- The second solid torus of the tube `farPairTube` is untwisted: the far circle and its
parallel, a concentric circle of the same plane, have linking number `0`, the flat disc bounded
by the far circle missing the parallel. -/
theorem sphereLinkingNumber_corePair_farPairTube_one :
    (farPairTube.corePair 1).sphereLinkingNumber 0 1 = 0 := by
  have h : farPairTube.corePair 1 = (farTube.corePair 0).toSphere := Knot.Link.ext fun j t => rfl
  rw [h, Knot.Link.sphereLinkingNumber_toSphere, Knot.Link.linkingNumber_symm]
  refine Knot.Link.linkingNumber_eq_zero_of_disc _ 1 0
    (D := fun w : ℂ => (!₂[6 + w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3))) ?_ ?_ ?_
  · have hD : Continuous fun w : ℂ => (!₂[6 + w.re, w.im, 0] : EuclideanSpace ℝ (Fin 3)) := by
      fun_prop
    exact hD.continuousOn
  · intro t
    rw [Knot.Tube.corePair_zero, farCircle_apply]
    ext j
    fin_cases j
    · simp [Knot.xyCircle, Complex.exp_ofReal_mul_I_re]
    · simp [Knot.xyCircle, Complex.exp_ofReal_mul_I_im]
    · simp [Knot.xyCircle]
  · rintro w hw ⟨t, ht⟩
    have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    set v := OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) 1 with hv
    have hpt : farTube.corePair 0 1 t = Knot.ExpTube.shiftFun 6 (t, v) := by
      show farTube 0 (t, (((1 : Fin 2) : ℕ) : ℂ)) = _
      rw [farTube_apply]
      simp [hv]
    rw [hpt] at ht
    have h0 : Real.exp v.re * Real.cos t + 6 = 6 + w.re :=
      congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) ht
    have h1 : Real.exp v.re * Real.sin t + 0 = w.im :=
      congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) ht
    rw [add_zero] at h1
    have hexp : 1 < Real.exp v.re := Real.one_lt_exp_iff.2 re_univBall_half_one_pos
    have hsq : ‖w‖ ^ 2 = Real.exp v.re ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← h1]
      have h0' : w.re = Real.exp v.re * Real.cos t := by linarith
      rw [h0']
      linear_combination Real.exp v.re ^ 2 * Real.cos_sq_add_sin_sq t
    nlinarith [norm_nonneg w]

variable {K₀ : Knot.Link (𝓡 3) S3 1}

/-- **A knot in a ball of `S¹ × S²`, by surgery.**  Let `T₀` be a tube of a knot whose solid torus
is the first, untwisted solid torus of the Hopf tube, and let `(M, o)` be an oriented 3-manifold
with a diffeomorphism `φ` onto `S¹ × S²`.  There are a map `g` of the sphere into `M`, a knot `K`
of `M` with a tube `TK`, and a point `v` of the 2-sphere such that: some homeomorphism `h` of `M`
onto the boundary of the trace along `T₀` sends `g x` to the class of `x` for every point `x`
outside the open solid torus, `g` is smooth outside the closed solid torus and carries there the
standard orientation of the sphere to `o`; `g` carries the image of the far tube in the sphere to
the tube `TK`, parametrizations included; and `φ` carries `TK` into the open ball
`(S¹ ∖ {1}) × (S² ∖ {v})` of `S¹ × S²`. -/
theorem exists_surgery_circle_prod_sphere_farTube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (T₀ : Knot.Tube K₀) (hT₀ : ∀ p, T₀ 0 p = hopfTube 0 0 p)
    (o : Manifold.Orientation (𝓡 3) M)
    (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (g : S3 → M) (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
      (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∃ h : M ≃ₜ Trace.surgeredSphere
          (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
            T₀ i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))),
        (∀ x, x ∉ T₀.openTube →
          (h (g x) : Trace (fun (i : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) =>
            T₀ i (Complex.arg (p.1 : ℂ), (p.2 : ℂ)))) =
            Trace.ball _ ⟨x, sphere_subset_closedBall x.2⟩) ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ g T₀.closedTubeᶜ ∧
        ∀ x, x ∉ T₀.closedTube → (Manifold.sphereOrientation 3).PreservesAt o g x) ∧
      (∀ p, g (Knot.stereoInv (farTube 0 p)) = TK 0 p) ∧
      ∀ p, (φ (TK 0 p)).1 ≠ 1 ∧ (φ (TK 0 p)).2 ≠ v := by
  have hT₁ : ∀ i p, farTube.toSphere i p ∈ greatCircle.complement := fun i p =>
    stereoInv_mem_complement_of_four_lt (four_lt_farTube_apply_zero i p)
  obtain ⟨g, K, TK, τ, hsurg, hTK, hτ, hφ⟩ :=
    exists_surgery_circle_prod_sphere_of_tube T₀ hT₀ farTube.toSphere hT₁ o φ
  have hinj : Function.Injective τ := by
    rcases hτ with hτ | hτ
    · intro a b hab
      rw [hτ a, hτ b] at hab
      exact hab
    · intro a b hab
      rw [hτ a, hτ b] at hab
      exact neg_injective hab
  refine ⟨g, K, TK, τ ⟨EuclideanSpace.single 2 1, by simp⟩, hsurg, fun p => hTK 0 p, fun p => ?_⟩
  rw [hφ 0 p]
  refine ⟨complChart_stereoInv_fst_ne_one (four_lt_farTube_apply_zero 0 p) _, fun h => ?_⟩
  have h2 := congrArg (fun q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    (q : EuclideanSpace ℝ (Fin 3)) 2) (hinj h)
  have h3 := complChart_height_lt ⟨farTube.toSphere 0 p, hT₁ 0 p⟩
  simp only [PiLp.single_apply, if_true] at h2
  linarith

end Kirby
