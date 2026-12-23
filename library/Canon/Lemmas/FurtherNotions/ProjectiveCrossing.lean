/-
A projective plane crosses a projective line of projective space once.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Canon.Manifold.Intersection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Tactic

/-!
# A projective line and a projective plane

The points of a great circle of the 3-sphere, up to sign, form a closed curve in projective space, a
projective line.  The projective plane `x₀ = 0` is transverse to it and crosses it in one point.

## Main results

* `FurtherNotions.ProjectiveCrossing.line`: the line.
* `FurtherNotions.ProjectiveCrossing.plane`: the plane.
* `FurtherNotions.ProjectiveCrossing.transverse_plane`, `FurtherNotions.ProjectiveCrossing.preimage_line`:
  their crossing.
-/

open scoped Manifold ContDiff EuclideanSpace RealInnerProductSpace
open Set Module Function Metric FinRealProjectiveSpace

noncomputable section

namespace FurtherNotions.ProjectiveCrossing

/-- The vectors of which the lines are the points of projective space. -/
abbrev Vec (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n + 1))

/-- The unit sphere of dimension `n`. -/
abbrev Sphere (n : ℕ) : Type := sphere (0 : Vec n) 1

/-! ### The line -/

/-- A great circle, run through with half the speed. -/
def circleVec (t : ℝ) : Vec 3 :=
  Real.cos (t / 2) • EuclideanSpace.single 0 1 + Real.sin (t / 2) • EuclideanSpace.single 1 1

theorem norm_circleVec (t : ℝ) : ‖circleVec t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [circleVec, Fin.sum_univ_four]

theorem hasDerivAt_circleVec (t : ℝ) : HasDerivAt circleVec
    ((-Real.sin (t / 2) * (1 / 2)) • EuclideanSpace.single 0 1 +
      (Real.cos (t / 2) * (1 / 2)) • EuclideanSpace.single 1 1) t :=
  have h := (hasDerivAt_id t).div_const 2
  (h.cos.smul_const _).add (h.sin.smul_const _)

theorem contDiff_circleVec : ContDiff ℝ ∞ circleVec := by
  have h : ContDiff ℝ ∞ fun t : ℝ => t / 2 := contDiff_id.div_const 2
  exact (h.cos.smul contDiff_const).add (h.sin.smul contDiff_const)

/-- The great circle in the sphere. -/
def circleCurve (t : ℝ) : Sphere 3 := ⟨circleVec t, mem_sphere_zero_iff_norm.2 (norm_circleVec t)⟩

theorem contMDiff_circleCurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ circleCurve :=
  ContMDiff.codRestrict_sphere contDiff_circleVec.contMDiff
    fun t => mem_sphere_zero_iff_norm.2 (norm_circleVec t)

/-- The velocity of the great circle, as a vector. -/
theorem coe_mfderiv_circleCurve (t r : ℝ) : mvfderiv (𝓡 3) ((↑) : Sphere 3 → Vec 3) (circleCurve t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) circleCurve t r) =
      r • ((-Real.sin (t / 2) * (1 / 2)) • EuclideanSpace.single 0 1 +
        (Real.cos (t / 2) * (1 / 2)) • EuclideanSpace.single 1 1) := by
  have h := mfderiv_comp t ((contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt (by simp))
    (contMDiff_circleCurve.mdifferentiableAt (by simp))
  refine (DFunLike.congr_fun h r).symm.trans ?_
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec 3) circleVec t r = _
  rw [mfderiv_eq_fderiv, (hasDerivAt_circleVec t).hasFDerivAt.fderiv]
  rfl

/-- The differential of the projection of the sphere. -/
def projDeriv {n : ℕ} (x : Sphere n) :
    TangentSpace (𝓡 n) x ≃L[ℝ] TangentSpace (𝓡 n) (proj n x) :=
  (isLocalDiffeomorph_proj x).mfderivToContinuousLinearEquiv (by simp)

theorem mfderiv_proj_circleCurve (t r : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => proj 3 (circleCurve t)) t r =
      projDeriv (circleCurve t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) circleCurve t r) :=
  DFunLike.congr_fun (mfderiv_comp t (contMDiff_proj.mdifferentiableAt (by simp))
    (contMDiff_circleCurve.mdifferentiableAt (by simp))) r

/-- **A projective line** of projective space. -/
def line : Knot.Link (𝓡 3) (FinRealProjectiveSpace 3) 1 where
  toFun _ t := proj 3 (circleCurve t)
  contMDiff' _ := contMDiff_proj.comp contMDiff_circleCurve
  periodic' _ t := proj_eq_proj_iff.2 (Or.inr (Subtype.ext (by
    show circleVec (t + 2 * Real.pi) = -circleVec t
    rw [circleVec, show (t + 2 * Real.pi) / 2 = t / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.sin_add_pi, neg_smul, neg_smul, ← neg_add]
    rfl)))
  mfderiv_ne_zero' _ t h := by
    have h1 : projDeriv (circleCurve t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) circleCurve t (1 : ℝ)) = 0 :=
      (mfderiv_proj_circleCurve t 1).symm.trans (DFunLike.congr_fun h (1 : ℝ))
    have h2 := coe_mfderiv_circleCurve t 1
    rw [(projDeriv _).map_eq_zero_iff.1 h1, map_zero] at h2
    have h3 : Real.sin (t / 2) = 0 := by simpa using congrArg (fun v : Vec 3 => v 0) h2
    have h4 : Real.cos (t / 2) = 0 := by simpa using congrArg (fun v : Vec 3 => v 1) h2
    simpa [h3, h4] using Real.cos_sq_add_sin_sq (t / 2)
  injective' i j s t h := by
    have key : Real.cos (s / 2) ^ 2 = Real.cos (t / 2) ^ 2 ∧
        Real.sin (s / 2) * Real.cos (s / 2) = Real.sin (t / 2) * Real.cos (t / 2) := by
      rcases proj_eq_proj_iff.1 h with e | e
      all_goals
        have h0 := congrArg (fun v : Sphere 3 => v.1 0) e
        have h1 := congrArg (fun v : Sphere 3 => v.1 1) e
        simp [circleCurve, circleVec] at h0 h1
        simp [h0, h1]
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have hc : Real.cos s = Real.cos t := by
      rw [← mul_div_cancel₀ s two_ne_zero, ← mul_div_cancel₀ t two_ne_zero, Real.cos_two_mul,
        Real.cos_two_mul, key.1]
    have hs : Real.sin s = Real.sin t := by
      rw [← mul_div_cancel₀ s two_ne_zero, ← mul_div_cancel₀ t two_ne_zero, Real.sin_two_mul,
        Real.sin_two_mul, mul_assoc, key.2, mul_assoc]
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact ⟨k, hk.trans (mul_comm _ _)⟩

/-! ### The plane -/

/-- The plane `x₀ = 0`. -/
def planeVec : Vec 2 →L[ℝ] Vec 3 :=
  ∑ i, (EuclideanSpace.proj i : Vec 2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single i.succ 1)

theorem planeVec_apply (v : Vec 2) : planeVec v = !₂[0, v 0, v 1, v 2] := by
  ext i
  fin_cases i <;> simp [planeVec, Fin.sum_univ_three]

theorem norm_planeVec (v : Vec 2) : ‖planeVec v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, planeVec_apply]
  simp [Fin.sum_univ_four, Fin.sum_univ_three]

/-- The sphere over the plane. -/
def planeSphere (y : Sphere 2) : Sphere 3 :=
  ⟨planeVec y, mem_sphere_zero_iff_norm.2 ((norm_planeVec y).trans (norm_eq_of_mem_sphere y))⟩

theorem contMDiff_planeSphere : ContMDiff (𝓡 2) (𝓡 3) ∞ planeSphere :=
  ContMDiff.codRestrict_sphere (planeVec.contMDiff.comp contMDiff_coe_sphere)
    fun y => mem_sphere_zero_iff_norm.2 ((norm_planeVec y).trans (norm_eq_of_mem_sphere y))

theorem injective_planeVec : Injective planeVec := fun v w h =>
  sub_eq_zero.1 (norm_eq_zero.1 (by rw [← norm_planeVec, map_sub, h, sub_self, norm_zero]))

/-- The inclusion of the projective plane, as a map. -/
def planeMap : FinRealProjectiveSpace 2 → FinRealProjectiveSpace 3 :=
  Projectivization.map planeVec.toLinearMap injective_planeVec

theorem planeMap_proj (y : Sphere 2) : planeMap (proj 2 y) = proj 3 (planeSphere y) := rfl

theorem contMDiff_planeMap : ContMDiff (𝓡 2) (𝓡 3) ∞ planeMap := fun q => by
  obtain ⟨y, rfl⟩ := surjective_proj 2 q
  have h := isLocalDiffeomorph_proj y
  refine ((contMDiff_proj.comp contMDiff_planeSphere).contMDiffAt.comp _
    h.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse_eventuallyEq_right] with p hp
  exact (congrArg planeMap hp.symm).trans (planeMap_proj _)

/-- **The projective plane** `x₀ = 0` of projective space. -/
def plane : C^∞⟮𝓡 2, FinRealProjectiveSpace 2; 𝓡 3, FinRealProjectiveSpace 3⟯ :=
  ⟨planeMap, contMDiff_planeMap⟩

/-! ### The crossing -/

/-- Where the sphere over the plane meets the great circle. -/
theorem eq_of_planeSphere_eq {y : Sphere 2} {t : ℝ} (h : planeSphere y = circleCurve t) :
    Real.cos (t / 2) = 0 ∧ y.1 0 = Real.sin (t / 2) ∧ y.1 1 = 0 ∧ y.1 2 = 0 := by
  have h1 : planeVec y = circleVec t := congrArg Subtype.val h
  rw [planeVec_apply] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [circleVec] using (congrArg (fun v : Vec 3 => v 0) h1).symm
  · simpa [circleVec] using congrArg (fun v : Vec 3 => v 1) h1
  · simpa [circleVec] using congrArg (fun v : Vec 3 => v 2) h1
  · simpa [circleVec] using congrArg (fun v : Vec 3 => v 3) h1

/-- Where the plane meets the line, a point of the sphere over the plane lies on the circle. -/
theorem exists_planeSphere_eq {q : FinRealProjectiveSpace 2} {t : ℝ}
    (h : planeMap q = proj 3 (circleCurve t)) :
    ∃ y : Sphere 2, proj 2 y = q ∧ planeSphere y = circleCurve t := by
  obtain ⟨y, rfl⟩ := surjective_proj 2 q
  rcases proj_eq_proj_iff.1 ((planeMap_proj y).symm.trans h) with e | e
  · exact ⟨y, rfl, e⟩
  · refine ⟨-y, proj_eq_proj_iff.2 (Or.inr rfl), ?_⟩
    rw [← neg_eq_iff_eq_neg.2 e]
    exact Subtype.ext (map_neg planeVec _)

/-- The differential of the sphere over the plane, at a point with the image `p`. -/
def planeDeriv {y : Sphere 2} {p : Sphere 3} (_h : planeSphere y = p) :
    TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 3) p :=
  mfderiv (𝓡 2) (𝓡 3) planeSphere y

theorem coe_planeDeriv {y : Sphere 2} {p : Sphere 3} (hy : planeSphere y = p)
    (u : TangentSpace (𝓡 2) y) :
    mvfderiv (𝓡 3) ((↑) : Sphere 3 → Vec 3) p (planeDeriv hy u) =
      planeVec (mvfderiv (𝓡 2) ((↑) : Sphere 2 → Vec 2) y u) := by
  subst hy
  have h := mfderiv_comp y ((contMDiff_coe_sphere (n := 3) (m := ∞)).mdifferentiableAt (by simp))
    (contMDiff_planeSphere.mdifferentiableAt (by simp))
  have h' := mfderiv_comp y planeVec.mdifferentiableAt
    ((contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiableAt (by simp))
  rw [planeVec.mfderiv_eq] at h'
  exact (DFunLike.congr_fun h u).symm.trans (DFunLike.congr_fun h' u)

theorem mfderiv_plane_proj {y : Sphere 2} {p : Sphere 3} (hy : planeSphere y = p)
    (u : TangentSpace (𝓡 2) y) :
    (show EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓡 2) (𝓡 3) planeMap (proj 2 y) (projDeriv y u)) =
      projDeriv p (planeDeriv hy u) := by
  subst hy
  have h := mfderiv_comp y (contMDiff_planeMap.mdifferentiableAt (by simp))
    ((contMDiff_proj (n := 2)).mdifferentiableAt (x := y) (by simp))
  have h' := mfderiv_comp y ((contMDiff_proj (n := 3)).mdifferentiableAt (by simp))
    (contMDiff_planeSphere.mdifferentiableAt (by simp))
  exact (DFunLike.congr_fun h u).symm.trans (DFunLike.congr_fun h' u)

/-- **The plane is transverse to the line.** -/
theorem transverse_plane (k : Fin 1) :
    Manifold.Transverse (𝓡 2) 𝓘(ℝ, ℝ) (𝓡 3) (id ∘ plane) (line k) := by
  intro q t hq v
  obtain ⟨y, rfl, hy⟩ := exists_planeSphere_eq hq
  obtain ⟨hc, h0, h1, h2⟩ := eq_of_planeSphere_eq hy
  have hs : Real.sin (t / 2) ≠ 0 := fun h => by
    simpa [hc, h] using Real.cos_sq_add_sin_sq (t / 2)
  let w : TangentSpace (𝓡 3) (circleCurve t) := (projDeriv (circleCurve t)).symm v
  let W : Vec 3 := mvfderiv (𝓡 3) ((↑) : Sphere 3 → Vec 3) (circleCurve t) w
  have hW1 : W 1 = 0 := by
    have h : W ∈ (ℝ ∙ (circleCurve t : Vec 3))ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := 3) (circleCurve t)]
      exact ⟨w, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h
    have h3 : (circleCurve t : Vec 3) = Real.sin (t / 2) • EuclideanSpace.single 1 1 := by
      show circleVec t = _
      rw [circleVec, hc, zero_smul, zero_add]
    rw [h3, inner_smul_left, EuclideanSpace.inner_single_left] at h
    simpa [hs] using h
  have hu : (!₂[0, W 2, W 3] : Vec 2) ∈ (ℝ ∙ (y : Vec 2))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [PiLp.inner_apply, Fin.sum_univ_three, h1, h2]
  rw [← range_mvfderiv_subtypeVal (n := 2) y] at hu
  obtain ⟨u, hu⟩ := hu
  have key : planeDeriv hy u +
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) circleCurve t (-(2 * W 0) / Real.sin (t / 2)) = w := by
    refine injective_mvfderiv_subtypeVal_sphere (n := 3) (circleCurve t) ?_
    rw [map_add, coe_planeDeriv, coe_mfderiv_circleCurve]
    have hu' : mvfderiv (𝓡 2) ((↑) : Sphere 2 → Vec 2) y u = !₂[0, W 2, W 3] := hu
    show _ = W
    rw [hu', planeVec_apply, hc]
    ext i
    fin_cases i
    · simp
      field_simp
    · simp [hW1]
    · simp
    · simp
  refine ⟨(projDeriv y u, -(2 * W 0) / Real.sin (t / 2)), ?_⟩
  refine Eq.trans ?_ (((map_add (projDeriv (circleCurve t)) _ _).symm.trans
    (congrArg (projDeriv (circleCurve t)) key)).trans
      ((projDeriv (circleCurve t)).apply_symm_apply v))
  exact congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => a + b) (mfderiv_plane_proj hy u)
    (mfderiv_proj_circleCurve t _)

/-- **The plane crosses the line once.** -/
theorem preimage_line : (id ∘ plane) ⁻¹' line.carrier =
    {proj 2 ⟨EuclideanSpace.single 0 1, by simp⟩} := by
  ext q
  constructor
  · intro hq
    obtain ⟨_, t, ht⟩ := mem_iUnion.1 hq
    obtain ⟨y, rfl, hy⟩ := exists_planeSphere_eq (show planeMap q = _ from ht.symm)
    obtain ⟨hc, h0, h1, h2⟩ := eq_of_planeSphere_eq hy
    have hs := Real.cos_sq_add_sin_sq (t / 2)
    rw [hc, zero_pow two_ne_zero, zero_add, sq_eq_one_iff, ← h0] at hs
    refine proj_eq_proj_iff.2 (hs.imp (fun h => Subtype.ext ?_) fun h => Subtype.ext ?_)
    all_goals
      ext i
      fin_cases i <;> simp [h, h1, h2]
  · rintro rfl
    refine mem_iUnion.2 ⟨0, Real.pi, ?_⟩
    show proj 3 (circleCurve Real.pi) = planeMap (proj 2 _)
    rw [planeMap_proj]
    congr 1
    refine Subtype.ext ?_
    show circleVec Real.pi = planeVec _
    rw [planeVec_apply, circleVec, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ext i
    fin_cases i <;> simp

end FurtherNotions.ProjectiveCrossing

end
