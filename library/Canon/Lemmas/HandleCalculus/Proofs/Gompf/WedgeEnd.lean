/-
The end of the torus less two circles which cross in one point.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleCircles
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleSlide
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.TorusCover
import Canon.Lemmas.Links2.Manifold.PuncturedTube
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph

/-!
# The end of the torus less the circles of a handle

## Main results

* `HandleCalculus.Gompf.isLocalDiffeomorphAt_wedgeEnd`, `HandleCalculus.Gompf.preservesAt_wedgeEnd`,
  `HandleCalculus.Gompf.injective_wedgeEnd`: the end is parametrised by the punctured plane.
* `HandleCalculus.Gompf.eventually_wedgeEnd_mem`: near the puncture it tends to the circles.
* `HandleCalculus.Gompf.isClosed_wedge_union`: the puncture is filled in by the circles.
-/

open Set Function Filter Topology Metric
open EuclideanGeometry (inversion inversion_inversion inversion_injective)
open Published2.Links.PuncturedTube (isLocalDiffeomorphAt_inversion inversion_ne_zero)
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Gompf

/-- The angles of the point of the torus with given coordinates off the two circles. -/
private def angles (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[π + 2 * Real.arctan (w 0), π - 2 * Real.arctan (w 1)]

private theorem contDiff_angles : ContDiff ℝ ∞ angles := by
  refine contDiff_euclidean.2 fun i => ?_
  have h : ∀ j : Fin 2, ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => Real.arctan (w j) :=
    fun j => Real.contDiff_arctan.comp (contDiff_euclidean.1 contDiff_id j)
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul (h 0))
  · exact contDiff_const.sub (contDiff_const.mul (h 1))

private theorem preservesAt_angles (w : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt (-Manifold.Orientation.euclidean 2) angles
      w := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal ![2 * (1 / (1 + w 0 ^ 2)), -(2 * (1 / (1 + w 1 ^ 2)))]
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
  have hd : ∀ j : Fin 2, HasStrictFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) => Real.arctan (w j))
      ((1 / (1 + w j ^ 2)) • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) w :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasStrictFDerivAt.arctan
  have hD : HasStrictFDerivAt angles D w := by
    refine hasStrictFDerivAt_euclidean.2 fun i => ?_
    fin_cases i
    · refine (((hd 0).const_mul 2).const_add π).congr_fderiv ?_
      ext v
      simp [D, A, Matrix.toLpLin_apply, mul_assoc]
    · refine (((hd 1).const_mul 2).const_sub π).congr_fderiv ?_
      ext v
      simp [D, A, Matrix.toLpLin_apply, mul_assoc]
  refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
    hD.hasFDerivAt.hasMFDerivAt.mfderiv ?_
  have h : LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = A.det := by
    simp [D, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rw [h, Matrix.det_diagonal, Fin.prod_univ_two]
  have h0 := fun j : Fin 2 => (by positivity : 0 < 2 * (1 / (1 + w j ^ 2)))
  simpa using mul_pos (h0 0) (h0 1)

/-- The coordinates of a point of the torus off the two circles. -/
private def coords (p : Circle × Circle) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(p.1 : ℂ).im / (1 - (p.1 : ℂ).re), (p.2 : ℂ).im / (1 - (p.2 : ℂ).re)]

private theorem neg_im_div_exp (x : ℝ) : -(Circle.exp (π + 2 * Real.arctan x) : ℂ).im /
    (1 - (Circle.exp (π + 2 * Real.arctan x) : ℂ).re) = x := by
  have h := (Real.cos_arctan_pos x).ne'
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_comm,
    Real.sin_add_pi, Real.cos_add_pi, Real.sin_two_mul, Real.cos_two_mul]
  conv_rhs => rw [← Real.tan_arctan x, Real.tan_eq_sin_div_cos]
  field_simp
  ring

private theorem exp_neg_im_div {z : Circle} (hz : z ≠ 1) :
    Circle.exp (π + 2 * Real.arctan (-(z : ℂ).im / (1 - (z : ℂ).re))) = z := by
  obtain ⟨x, rfl⟩ : ∃ x, Circle.exp (π + 2 * Real.arctan x) = z := by
    have h1 : Complex.arg (-z : Circle) ≠ π := fun h => hz (by
      rw [← neg_neg z, ← Circle.exp_arg (-z), h]
      exact Circle.ext (by simp [Circle.coe_exp]))
    have h2 := Complex.neg_pi_lt_arg (-z : Circle)
    have h3 := lt_of_le_of_ne (Complex.arg_le_pi (-z : Circle)) h1
    refine ⟨Real.tan (Complex.arg (-z : Circle) / 2), ?_⟩
    rw [Real.arctan_tan (by linarith) (by linarith), mul_div_cancel₀ _ two_ne_zero, Circle.exp_add,
      Circle.exp_arg]
    exact Circle.ext (by simp [Circle.coe_exp])
  rw [neg_im_div_exp]

private theorem wedgeEnd_eq (v : EuclideanSpace ℝ (Fin 2)) :
    wedgeEnd v = torusCover (angles (inversion 0 1 v)) := by
  have h : ∀ i, inversion 0 1 v i = v i / ‖v‖ ^ 2 := fun i => by
    simp [inversion, div_eq_inv_mul]
  simp [wedgeEnd, torusCover, angles, h]

private theorem coords_wedgeEnd (v : EuclideanSpace ℝ (Fin 2)) :
    coords (wedgeEnd v) = inversion 0 1 v := by
  rw [wedgeEnd_eq]
  ext i
  fin_cases i
  · exact neg_im_div_exp _
  · have h := neg_im_div_exp (-(inversion 0 1 v 1))
    rw [Real.arctan_neg, mul_neg, ← sub_eq_add_neg, neg_div, neg_inj] at h
    exact h

private theorem wedgeEnd_inversion_coords {p : Circle × Circle} (hp : p ∉ wedge) :
    wedgeEnd (inversion 0 1 (coords p)) = p := by
  obtain ⟨h1, h2⟩ := not_or.1 hp
  rw [wedgeEnd_eq, inversion_inversion _ one_ne_zero]
  refine Prod.ext (exp_neg_im_div h1) ?_
  have h := exp_neg_im_div h2
  rwa [neg_div, Real.arctan_neg, mul_neg, ← sub_eq_add_neg] at h

private theorem exp_ne_one (x : ℝ) : Circle.exp (π + 2 * Real.arctan x) ≠ 1 := fun h => by
  have h1 := neg_im_div_exp x
  rw [h] at h1
  obtain rfl : x = 0 := by simpa using h1.symm
  have h2 := congrArg (fun z : Circle => (z : ℂ).re) h
  simp [Circle.coe_exp] at h2
  norm_num at h2

/-- The end of the torus does not meet the circles. -/
theorem wedgeEnd_notMem_wedge (v : EuclideanSpace ℝ (Fin 2)) : wedgeEnd v ∉ wedge := by
  rw [wedgeEnd_eq]
  rintro (h | h)
  · exact exp_ne_one _ h
  · refine exp_ne_one (-(inversion 0 1 v 1)) ?_
    rw [Real.arctan_neg, mul_neg, ← sub_eq_add_neg]
    exact h

theorem injective_wedgeEnd : Injective wedgeEnd := fun v w h =>
  inversion_injective 0 one_ne_zero (by rw [← coords_wedgeEnd, ← coords_wedgeEnd, h])

/-- **The end of the torus less the circles** is parametrised by the punctured plane. -/
theorem isLocalDiffeomorphAt_wedgeEnd {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ wedgeEnd v := by
  have h1 : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ angles (inversion 0 1 v) :=
    (preservesAt_angles _).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (.of_forall contDiff_angles.contMDiff)
  have h2 := ((isLocalDiffeomorphAt_inversion hv).comp _ _ h1).comp _ _ (isPositive_torusCover.1 _)
  rwa [← show wedgeEnd = torusCover ∘ angles ∘ inversion 0 1 from funext wedgeEnd_eq] at h2

theorem preservesAt_wedgeEnd {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    (Manifold.Orientation.euclidean 2).PreservesAt
      (Surface.circleOrientation.prod Surface.circleOrientation) wedgeEnd v := by
  have h1 := (preservesAt_angles (inversion 0 1 v)).neg
  rw [Manifold.Orientation.neg_neg] at h1
  have hi := isLocalDiffeomorphAt_inversion hv
  have ha := contDiff_angles.contMDiff.mdifferentiableAt (x := inversion 0 1 v) (by simp)
  have h2 := h1.comp (Manifold.Orientation.preservesAt_neg_inversion _ hv) ha
    (hi.mdifferentiableAt (by simp))
  have h3 := (isPositive_torusCover.2 _).comp h2
    ((isPositive_torusCover.1 _).mdifferentiableAt (by simp))
    (ha.comp _ (hi.mdifferentiableAt (by simp)))
  rwa [← show wedgeEnd = torusCover ∘ angles ∘ inversion 0 1 from funext wedgeEnd_eq] at h3

private theorem continuousOn_coords : ContinuousOn coords wedgeᶜ := by
  have hz : ∀ {z : Circle}, z ≠ 1 → 1 - (z : ℂ).re ≠ 0 := fun {z} hz h => by
    have h1 := exp_neg_im_div hz
    rw [h, div_zero, Real.arctan_zero, mul_zero, add_zero] at h1
    rw [← h1] at h
    simp [Circle.coe_exp] at h
  have hc : Continuous fun z : Circle => (z : ℂ) := continuous_induced_dom
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · exact ((Complex.continuous_im.comp (hc.comp continuous_fst)).neg.continuousOn).div
      (continuous_const.sub (Complex.continuous_re.comp (hc.comp continuous_fst))).continuousOn
      fun p hp => hz fun h => hp (Or.inl h)
  · exact ((Complex.continuous_im.comp (hc.comp continuous_snd)).continuousOn).div
      (continuous_const.sub (Complex.continuous_re.comp (hc.comp continuous_snd))).continuousOn
      fun p hp => hz fun h => hp (Or.inr h)

private theorem norm_inversion (v : EuclideanSpace ℝ (Fin 2)) : ‖inversion 0 1 v‖ = ‖v‖⁻¹ := by
  simpa using EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 2)) v 1

/-- Near the puncture the end tends to the circles. -/
theorem eventually_wedgeEnd_mem {O : Set (Circle × Circle)} (hO : IsOpen O) (h : wedge ⊆ O) :
    ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)), wedgeEnd v ∈ O := by
  obtain ⟨R, hR⟩ := (hO.isClosed_compl.isCompact.image_of_continuousOn
    (continuousOn_coords.mono (compl_subset_compl.2 h))).isBounded.exists_norm_le
  have hR' : 0 < (|R| + 1)⁻¹ := by positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR')] with v h0 h1
  by_contra hv
  have h2 := hR _ ⟨_, hv, rfl⟩
  rw [coords_wedgeEnd, norm_inversion] at h2
  rw [mem_ball_zero_iff, lt_inv_comm₀ (norm_pos_iff.2 h0) (by positivity)] at h1
  linarith [le_abs_self R]

/-- The puncture is filled in by the circles. -/
theorem isClosed_wedge_union {δ : ℝ} (hδ : 0 < δ) :
    IsClosed (wedge ∪ wedgeEnd '' (closedBall 0 δ \ {0})) := by
  have h := continuousOn_coords.isOpen_inter_preimage isCompact_wedge.isClosed.isOpen_compl
    (isOpen_ball (x := 0) (ε := δ⁻¹))
  refine isOpen_compl_iff.1 ?_
  convert h using 1
  ext p
  rw [compl_union]
  refine and_congr_right fun hp => ⟨fun h1 => ?_, ?_⟩
  · rw [mem_preimage, mem_ball_zero_iff]
    refine not_le.1 fun h2 => h1 ⟨_, ⟨?_, fun h3 => ?_⟩, wedgeEnd_inversion_coords hp⟩
    · rw [mem_closedBall_zero_iff, norm_inversion]
      exact inv_le_of_inv_le₀ hδ h2
    · have h4 := norm_inversion (coords p)
      rw [mem_singleton_iff.1 h3, norm_zero] at h4
      exact absurd h4 (inv_pos.2 ((inv_pos.2 hδ).trans_le h2)).ne
  · rintro h1 ⟨v, ⟨h2, h3⟩, rfl⟩
    rw [mem_preimage, coords_wedgeEnd, mem_ball_zero_iff, norm_inversion,
      inv_lt_inv₀ (norm_pos_iff.2 h3) hδ] at h1
    exact h1.not_ge (mem_closedBall_zero_iff.1 h2)

end HandleCalculus.Gompf
