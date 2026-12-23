/-
The restriction of the almost complex structure of the product of the 2-sphere and the disc.
-/
import Canon.Lemmas.EulerStructure.Homologous
import Canon.Lemmas.FloerAnalysis.SpinCFour.OutwardNormal
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Manifold.OutwardOfNegative
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SphereCircle.Boundary
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SphereCircle.Turning

/-!
# The restriction to `S² × S¹`

On the boundary of `S² × D²` the left multiplication by the point of the sphere turns the opposite
of the velocity of the circles to the outward radius of the disc.  So this field is a positive
normal of the complex tangencies for the orientation opposite to that of the boundary.

## Main definitions

* `FurtherNotions.SphereDisc.circleField`: the velocity of the circles.

## Main results

* `FurtherNotions.SphereDisc.restrictsTo`: the `Spin^c` structure restricts to the class of the opposite
  field.
-/

open Set Function BordismB Kirby.UnknotZeroTrace
open FloerAnalysis FloerAnalysis.QuaternionModel
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SphereDisc

/-- The rotation of the circles of `S² × S¹`. -/
def turn (p : SphereCircle.Carrier) (t : ℝ) : SphereCircle.Carrier :=
  SphereCircle.prod.symm ((SphereCircle.prod p).1, (SphereCircle.prod p).2 * Circle.exp t)

/-- The velocity of the rotation of the circles. -/
def circleField (p : SphereCircle.Carrier) : TangentSpace (𝓡 3) p :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (turn p) 0 (1 : ℝ)

/-- The rotation by zero is the identity. -/
theorem turn_zero (p : SphereCircle.Carrier) : turn p 0 = p := by
  simp [turn]

/-- The rotation is smooth. -/
theorem contMDiff_turn : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
    fun q : SphereCircle.Carrier × ℝ => turn q.1 q.2 := by
  have h : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 1)) ∞
      fun q : SphereCircle.Carrier × ℝ => SphereCircle.prod q.1 :=
    SphereCircle.prod.contMDiff.comp contMDiff_fst
  exact SphereCircle.prod.symm.contMDiff.comp
    (h.fst.prodMk (h.snd.mul (contMDiff_circleExp.comp contMDiff_snd)))

/-- The velocity of the circles is continuous. -/
theorem continuous_circleField : Continuous fun p : SphereCircle.Carrier =>
    (⟨p, circleField p⟩ : TangentBundle (𝓡 3) SphereCircle.Carrier) := by
  have h1 : Continuous fun p : SphereCircle.Carrier =>
      ((⟨p, 0⟩ : TangentBundle (𝓡 3) SphereCircle.Carrier),
        (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (Bundle.Trivialization.continuous_zeroSection ℝ).prodMk continuous_const
  refine ((contMDiff_turn.continuous_tangentMap (by simp)).comp
    ((contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp h1)).congr fun p => ?_
  have h2 := ((contMDiff_turn (p, 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
    ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) p (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ)))
  exact Manifold.tangentBundle_mk_eq (𝓡 3) (turn_zero p)
    (congrArg (fun D => D (1 : ℝ)) h2.mfderiv).symm

/-- The velocity in `ℝ⁴` of a curve on the boundary. -/
theorem mfderiv_place_boundaryIncl {γ : ℝ → SphereCircle.Carrier} {p : SphereCircle.Carrier}
    (h0 : γ 0 = p) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0) {v : R4}
    (hv : HasDerivAt (fun t => place (boundaryIncl (γ t))) v 0) {u : R3}
    (hu : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ) = u) :
    mfderiv (𝓡∂ 4) (𝓡 4) place (boundaryIncl p) (mfderiv (𝓡 3) (𝓡∂ 4) boundaryIncl p u) = v := by
  subst h0
  subst hu
  have h1 := ((contMDiff_place.mdifferentiableAt (by simp)).hasMFDerivAt.comp (γ 0)
    (contMDiff_boundaryIncl.mdifferentiableAt (by simp)).hasMFDerivAt).comp (0 : ℝ) hγ.hasMFDerivAt
  let D : ℝ →L[ℝ] R4 := ((mfderiv (𝓡∂ 4) (𝓡 4) place (boundaryIncl (γ 0))).comp
    (mfderiv (𝓡 3) (𝓡∂ 4) boundaryIncl (γ 0))).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0)
  have h2 : HasFDerivAt (fun t : ℝ => place (boundaryIncl (γ t))) D 0 := h1.hasFDerivAt
  exact h2.hasDerivAt.unique hv

/-- A boundary point in `ℝ⁴`. -/
theorem place_boundaryIncl_eq_germVec (p : SphereCircle.Carrier) : place (boundaryIncl p) =
    germVec (0, (SphereCircle.prod p).1.1, (SphereCircle.prod p).2) := by
  simp [place_boundaryIncl, germVec]

/-- The velocity of the circles in `ℝ⁴`. -/
theorem mfderiv_place_circleField (p : SphereCircle.Carrier) :
    mfderiv (𝓡∂ 4) (𝓡 4) place (boundaryIncl p)
      (mfderiv (𝓡 3) (𝓡∂ 4) boundaryIncl p (circleField p)) =
    fderiv ℝ germVec (0, (SphereCircle.prod p).1.1, (SphereCircle.prod p).2)
      (0, 0, (SphereCircle.prod p).2 * Complex.I) := by
  refine mfderiv_place_boundaryIncl (turn_zero p) ((contMDiff_turn.comp
    (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)) ?_ rfl
  rcases hq : SphereCircle.prod p with ⟨y, z⟩
  have h1 : HasDerivAt (fun t : ℝ => (z * Complex.exp (t * Complex.I) : ℂ)) (z * Complex.I) 0 := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I).cexp.const_mul (z : ℂ)
    simpa using h
  have h2 : HasDerivAt (fun t : ℝ => ((0 : ℝ), y.1, (z * Complex.exp (t * Complex.I) : ℂ)))
      (0, 0, z * Complex.I) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk h1)
  have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by
    simpa using (contDiff_germVec.differentiable (by simp) ((0 : ℝ), y.1, (z : ℂ))).hasFDerivAt) h2
  refine h3.congr_of_eventuallyEq (.of_forall fun t => ?_)
  refine (place_boundaryIncl_eq_germVec (turn p t)).trans (congrArg germVec ?_)
  rw [turn, SphereCircle.prod.apply_symm_apply, hq]
  simp [Circle.coe_exp]

/-- The multiplication by `y` turns the opposite of the velocity of the circles to the radius. -/
theorem mulUnit_neg_fderiv_germVec {y : R3} (hy : ‖y‖ = 1) (z : ℂ) :
    mulUnit (fun i => y i) (-fderiv ℝ germVec (0, y, z) (0, 0, z * Complex.I)) =
      fderiv ℝ germVec (0, y, z) (1, 0, 0) := by
  have h := EuclideanSpace.real_norm_sq_eq y
  rw [hy, Fin.sum_univ_three] at h
  rw [mulUnit_apply, fderiv_germVec, fderiv_germVec]
  ext i
  fin_cases i <;> simp
  · linear_combination -z.re * h
  all_goals ring

/-- The function that is zero on the boundary decreases along the radius. -/
theorem fderiv_depth_neg {y : R3} (hy : ‖y‖ = 1) (z : Circle) :
    fderiv ℝ depth (germVec (0, y, z)) (fderiv ℝ germVec (0, y, z) (1, 0, 0)) < 0 := by
  obtain ⟨d, hd, h⟩ := exists_hasDerivAt_depth hy (norm_toPlane_circle z)
  have h1 : HasDerivAt (fun t : ℝ => (t, y, (z : ℂ))) (1, 0, 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
  have h2 := (differentiable_depth _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((contDiff_germVec.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
  exact (h2.unique h).trans_lt hd

/-- The velocity of the circles is a field without zeros. -/
theorem isRelativeVectorField_circleField :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) circleField := by
  refine ⟨continuous_circleField, fun p h0 => ?_, fun p hp => ?_⟩
  · have hy := mem_sphere_zero_iff_norm.1 (SphereCircle.prod p).1.2
    have h1 := mfderiv_place_circleField p
    rw [h0, map_zero, map_zero] at h1
    have h2 : fderiv ℝ germVec (0, (SphereCircle.prod p).1.1, (SphereCircle.prod p).2)
      (0, 0, (SphereCircle.prod p).2 * Complex.I) = 0 := h1.symm
    have h3 := fderiv_depth_neg hy (SphereCircle.prod p).2
    rw [← mulUnit_neg_fderiv_germVec hy, h2, neg_zero, map_zero, map_zero] at h3
    exact lt_irrefl _ h3
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hp
    exact hp.elim

/-- So is the opposite field. -/
theorem isRelativeVectorField_neg_circleField :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun p => -circleField p :=
  isRelativeVectorField_circleField.neg

/-- A vector at the boundary that is the outward radius in `ℝ⁴` points outward. -/
theorem isOutwardPointing_of_mfderiv_place {p : SphereCircle.Carrier}
    {v : TangentSpace (𝓡∂ 4) (boundaryIncl p)}
    (hv : mfderiv (𝓡∂ 4) (𝓡 4) place (boundaryIncl p) v =
      fderiv ℝ germVec (0, (SphereCircle.prod p).1.1, (SphereCircle.prod p).2) (1, 0, 0)) :
    Manifold.IsOutwardPointing (𝓡∂ 4) (boundaryIncl p) v := by
  have hL : HasMFDerivAt (𝓡∂ 4) 𝓘(ℝ, ℝ) (fun x => depth (place x)) (boundaryIncl p)
      ((fderiv ℝ depth (place (boundaryIncl p))).comp
        (mfderiv (𝓡∂ 4) (𝓡 4) place (boundaryIncl p))) :=
    (differentiable_depth _).hasFDerivAt.hasMFDerivAt.comp _
      (contMDiff_place.mdifferentiableAt (by simp)).hasMFDerivAt
  have hneg : fderiv ℝ depth (place (boundaryIncl p))
      (mfderiv (𝓡∂ 4) (𝓡 4) place (boundaryIncl p) v) < 0 := by
    rw [hv, place_boundaryIncl_eq_germVec]
    exact fderiv_depth_neg (mem_sphere_zero_iff_norm.1 (SphereCircle.prod p).1.2) _
  refine (Manifold.isOutwardPointing_iff_mfderiv_neg (isBoundary.2.2.1.le (mem_range_self p))
    hL.mdifferentiableAt (fun x => ?_) (fun h0 => ?_) v).2 ?_
  · exact (depth_place_boundaryIncl p).trans_le (depth_place_nonneg x)
  · rw [hL.mfderiv] at h0
    refine hneg.ne ?_
    change ((fderiv ℝ depth (place (boundaryIncl p))).comp
      (mfderiv (𝓡∂ 4) (𝓡 4) place (boundaryIncl p))) v = 0
    rw [h0]
    rfl
  · rw [hL.mfderiv]
    exact hneg

/-- **The restriction to the boundary**: the `Spin^c` structure of the left multiplication by the
point of the sphere restricts to the class of the opposite of the velocity of the circles. -/
theorem restrictsTo {S : AlmostComplexPair orientation} (hS : IsTurning S) :
    RestrictsTo (-SphereCircle.manifold.orientation) boundaryIncl S.spinC
      (Manifold.VectorFieldClass.mk _ isRelativeVectorField_neg_circleField) := by
  refine ⟨⟨contMDiff_boundaryIncl, boundaryIncl.continuous.isClosedEmbedding boundaryIncl_injective,
    isBoundary.2.2.2.1, fun p => isBoundary.2.2.1.le (mem_range_self p)⟩, S, rfl, _, _,
    isPositiveNormal_of_isOutwardPointing isBoundary S fun p =>
      isOutwardPointing_of_mfderiv_place ?_, rfl⟩
  have h1 : (toFilling.symm (boundaryIncl p)).1 = (SphereCircle.prod p).1 :=
    congrArg Prod.fst (toFilling.symm_apply_apply _)
  rw [hS.2, map_neg, map_neg, mfderiv_place_circleField, h1]
  exact mulUnit_neg_fderiv_germVec (mem_sphere_zero_iff_norm.1 (SphereCircle.prod p).1.2) _

end FurtherNotions.SphereDisc
