/-
The hemisphere bounded by a great circle of the 3-sphere: orientation, contractibility, push-offs.
-/
import Canon.Lemmas.Knot.EquatorialSurfaces
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Knot.Basic
import Canon.Bordism.Basic
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Pullback
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.Pullback
import Mathlib.Topology.Homotopy.Contractible

/-!
# The disc of the great circle

The great circle `SeifertSurface.Hemisphere.knot` of the 3-sphere as a link, the orientation that
the closed hemisphere bounded by it takes from the plane, the contractibility of the hemisphere
and of its complement, a small circle in it with its push-off, and the great circle that links
it once.
-/

noncomputable section

namespace SeifertSurface.GreatCircleDisc

open Set Module Metric
open scoped Manifold ContDiff InnerProductSpace
open SeifertSurface.Hemisphere

/-- The 3-sphere, the unit sphere of `ℝ⁴`. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

local instance : ChartedSpace (EuclideanHalfSpace 2) Hemi := hemiChartedSpace

local instance : IsManifold (𝓡∂ 2) ∞ Hemi := hemiIsManifold

local instance : CompactSpace Hemi := hemiCompactSpace

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

local instance : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

/-- A subset of the sphere that contains the point `q`, omits `-q` and contains, with a point,
the normalised segment from it to `q`, is contractible. -/
theorem contractibleSpace_of_segment {A : Set S3} (q : S3) (hq : q ∈ A)
    (hne : ∀ p ∈ A, (p : E4) ≠ -(q : E4))
    (hseg : ∀ p ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : S3, ∀ c : ℝ, 0 < c →
      (r : E4) = c • ((1 - s) • (p : E4) + s • (q : E4)) → r ∈ A) :
    ContractibleSpace A := by
  have hpos : ∀ (p : A) (s : unitInterval),
      (1 - (s : ℝ)) • (p.1 : E4) + (s : ℝ) • (q : E4) ≠ 0 := by
    intro p s h
    have hp := norm_eq_of_mem_sphere p.1
    have hq1 := norm_eq_of_mem_sphere q
    have h' : (1 - (s : ℝ)) • (p.1 : E4) = -((s : ℝ) • (q : E4)) := eq_neg_of_add_eq_zero_left h
    have hn := congrArg norm h'
    rw [norm_neg, norm_smul, norm_smul, hp, hq1, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 s.2.2), abs_of_nonneg s.2.1] at hn
    rw [hn, ← smul_neg] at h'
    exact hne p.1 p.2 (smul_right_injective E4 (show (s : ℝ) ≠ 0 by linarith) h')
  let f : unitInterval × A → E4 := fun w =>
    (1 - (w.1 : ℝ)) • (w.2.1 : E4) + (w.1 : ℝ) • (q : E4)
  have hf : Continuous f := by fun_prop
  let g : unitInterval × A → S3 := fun w => ⟨‖f w‖⁻¹ • f w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hpos w.2 w.1))]⟩
  have hg : Continuous g :=
    ((hf.norm.inv₀ fun w => norm_ne_zero_iff.2 (hpos w.2 w.1)).smul hf).subtype_mk _
  have hgA : ∀ w, g w ∈ A := fun w =>
    hseg w.2.1 w.2.2 w.1 w.1.2 (g w) ‖f w‖⁻¹
      (inv_pos.2 (norm_pos_iff.2 (hpos w.2 w.1))) rfl
  have : Nonempty A := ⟨⟨q, hq⟩⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨q, hq⟩, ⟨⟨⟨fun w => ⟨g w, hgA w⟩, hg.subtype_mk _⟩, fun p => ?_, fun p => ?_⟩⟩⟩
  · refine Subtype.ext (Subtype.ext ?_)
    simp [g, f, norm_eq_of_mem_sphere]
  · refine Subtype.ext (Subtype.ext ?_)
    simp [g, f, norm_eq_of_mem_sphere]

/-- The point `(0, 0, a, 0)` of the sphere, for `a = ± 1`. -/
def vertical (a : ℝ) (ha : a ^ 2 = 1) : S3 :=
  ⟨a • e 2, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs]
    simp [e, (abs_eq zero_le_one).2 (sq_eq_one_iff.1 ha)]⟩

theorem contractibleSpace_hemi : ContractibleSpace Hemi := by
  refine contractibleSpace_of_segment (vertical 1 (by norm_num))
    ⟨by simp [vertical, e], by simp [vertical, e]⟩ (fun p hp h => ?_) fun p hp s hs r c hc hr => ?_
  · have h2 := congrArg (fun v : E4 => v 2) h
    simp [vertical, e] at h2
    linarith [hp.2]
  · refine ⟨?_, ?_⟩
    · rw [hr]
      simp [vertical, e, hp.1]
    · rw [hr]
      simp [vertical, e]
      nlinarith [mul_nonneg hc.le (mul_nonneg (sub_nonneg.2 hs.2) hp.2), mul_nonneg hc.le hs.1]

theorem contractibleSpace_compl_hemi : ContractibleSpace ↥hemiᶜ := by
  refine contractibleSpace_of_segment (vertical (-1) (by norm_num))
    (fun h => ?_) (fun p hp h => hp ?_) fun p hp s hs r c hc hr hmem => hp ?_
  · have := h.2
    simp [vertical, e] at this
    linarith
  · have h2 := congrArg (fun v : E4 => v 2) h
    have h3 := congrArg (fun v : E4 => v 3) h
    simp [vertical, e] at h2 h3
    exact ⟨h3, by rw [h2]; norm_num⟩
  · have h3 := hmem.1
    have h2 := hmem.2
    rw [hr] at h2 h3
    simp [vertical, e, hc.ne'] at h2 h3
    have h2' : 0 ≤ (1 - s) * (p : E4) 2 + -s :=
      nonneg_of_mul_nonneg_right (by linarith) hc
    have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h => by rw [h] at h2'; linarith
    refine ⟨?_, ?_⟩
    · rcases h3 with h3 | h3
      · linarith
      · exact h3
    · nlinarith [hs.1]

/-- The great circle `z ↦ (0, 0, re z, im z)`, the partner of the great circle `knot`. -/
def partner (z : Circle) : S3 :=
  ⟨(z : ℂ).re • e 2 + (z : ℂ).im • e 3, by
    have h : ‖(z : ℂ).re • e 2 + (z : ℂ).im • e 3‖ ^ 2 = 1 := by
      rw [norm_sq_E4]
      simp [e]
      have hz := Circle.normSq_coe z
      rw [Complex.normSq_apply] at hz
      linear_combination hz
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg ((z : ℂ).re • e 2 + (z : ℂ).im • e 3)]⟩

theorem partner_notMem_range_knot (z : Circle) : partner z ∈ (range knot)ᶜ := by
  rintro ⟨w, hw⟩
  have h := congrArg (fun p : S3 => (p : E4)) hw
  have h2 := congrArg (fun v : E4 => v 2) h
  have h3 := congrArg (fun v : E4 => v 3) h
  simp [knot_apply, partner, e] at h2 h3
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply, ← h2, ← h3] at hz
  norm_num at hz

/-- The partner circle as a curve in the complement of the great circle. -/
def partnerCurve : C(Circle, ↥(range knot)ᶜ) :=
  ⟨fun z => ⟨partner z, partner_notMem_range_knot z⟩, by unfold partner; fun_prop⟩

/-- The great circle as a knot in the 3-sphere. -/
def unknot : Knot.Link (𝓡 3) S3 1 where
  toFun _ t := knot (Circle.exp t)
  contMDiff' _ := (isSmoothEmbedding_knot.comp_circleExp (by simp)).1
  periodic' _ := (isSmoothEmbedding_knot.comp_circleExp (by simp)).2.1
  mfderiv_ne_zero' _ t := (isSmoothEmbedding_knot.comp_circleExp (by simp)).2.2.1 t
  injective' i j s t h :=
    ⟨Subsingleton.elim i j, (isSmoothEmbedding_knot.comp_circleExp (by simp)).2.2.2 s t h⟩

theorem carrier_unknot : unknot.carrier = range knot := by
  ext p
  constructor
  · rintro hp
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exact ⟨_, rfl⟩
  · rintro ⟨z, rfl⟩
    exact mem_iUnion.2 ⟨0, Complex.arg z, congrArg knot (Circle.exp_arg z)⟩

/-- The projection of the hemisphere to the plane from the point `(0, 0, -1, 0)`. -/
def planeProj (p : E4) : E2 := (1 + p 2)⁻¹ • WithLp.toLp 2 ![p 0, p 1]

/-- The inverse of the projection. -/
def planeLift (u : E2) : E4 :=
  (1 + ‖u‖ ^ 2)⁻¹ • WithLp.toLp 2 ![2 * u 0, 2 * u 1, 1 - ‖u‖ ^ 2, 0]

theorem denom_hemi_pos (x : Hemi) : 0 < 1 + (x.1 : E4) 2 := by
  have := x.2.2
  linarith

theorem planeLift_planeProj (x : Hemi) : planeLift (planeProj x.1) = x.1 := by
  have hd := denom_hemi_pos x
  have hn := norm_sq_E4 (x.1 : E4)
  rw [norm_eq_of_mem_sphere x.1, x.2.1] at hn
  have hu : ‖planeProj x.1‖ ^ 2 = (1 - (x.1 : E4) 2) / (1 + (x.1 : E4) 2) := by
    rw [norm_sq_E2]
    simp [planeProj]
    field_simp
    linear_combination -hn
  have h3 := x.2.1
  refine E4_ext ?_ ?_ ?_ ?_ <;> simp only [planeLift, hu] <;> simp [planeProj, h3] <;>
    field_simp <;> ring

theorem contDiffAt_planeProj {p : E4} (hp : 1 + p 2 ≠ 0) : ContDiffAt ℝ ∞ planeProj p := by
  refine ((contDiff_const.add (contDiff_coord4 2)).contDiffAt.inv hp).smul ?_
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · exact (contDiff_coord4 0).contDiffAt
  · exact (contDiff_coord4 1).contDiffAt

theorem contDiff_planeLift : ContDiff ℝ ∞ planeLift := by
  refine ((contDiff_const.add (contDiff_norm_sq ℝ)).inv fun u => by positivity).smul ?_
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul ((contDiff_piLp 2).1 contDiff_id 0)
  · exact contDiff_const.mul ((contDiff_piLp 2).1 contDiff_id 1)
  · exact contDiff_const.sub (contDiff_norm_sq ℝ)
  · exact contDiff_const

/-- The differential of the inclusion of the hemisphere in `ℝ⁴`. -/
def dVal (x : Hemi) : E2 →L[ℝ] E4 := fderiv ℝ (psi (idx x)) (phi (idx x) x.1.1)

theorem dVal_injective (x : Hemi) : Function.Injective (dVal x) := by
  set b := idx x
  set w := phi b x.1.1
  have hd : 1 - sg b * psi b w 0 ≠ 0 :=
    (denom_pos b (psi_norm b w) (psi_three b w) (psi_ne b w)).ne'
  have h := ((contDiffAt_phi b hd).differentiableAt (by simp)).hasFDerivAt.comp w
    ((contDiff_psi b).differentiable (by simp) w).hasFDerivAt
  have h' : phi b ∘ psi b = id := funext (phi_psi b)
  rw [h'] at h
  intro v v' hv
  have := h.unique (hasFDerivAt_id w)
  have hv1 := congrArg (fun D : E2 →L[ℝ] E2 => D v) this
  have hv2 := congrArg (fun D : E2 →L[ℝ] E2 => D v') this
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv1 hv2
  rw [← hv1, ← hv2]
  exact congrArg _ hv

/-- The differential of the projection, on the tangent plane at `x`. -/
def dProj (x : Hemi) : E2 →L[ℝ] E2 := (fderiv ℝ planeProj x.1).comp (dVal x)

theorem hasMFDerivAt_planeProj (x : Hemi) :
    HasMFDerivAt (𝓡∂ 2) (𝓡 2) (fun y : Hemi => planeProj y.1) x (dProj x) :=
  HasMFDerivAt.comp (g := planeProj) (f := fun y : Hemi => (y.1 : E4)) x
    ((contDiffAt_planeProj (denom_hemi_pos x).ne').differentiableAt
      (by simp)).hasFDerivAt.hasMFDerivAt
    (hasMFDerivAt_val x)

theorem dProj_injective (x : Hemi) : Function.Injective (dProj x) := by
  have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E4) (fun y : Hemi => planeLift (planeProj y.1)) x
      ((fderiv ℝ planeLift (planeProj x.1)).comp (dProj x)) :=
    ((contDiff_planeLift.differentiable (by simp)) _).hasFDerivAt.hasMFDerivAt.comp x
      (hasMFDerivAt_planeProj x)
  rw [show (fun y : Hemi => planeLift (planeProj y.1)) = fun y : Hemi => (y.1 : E4) from
    funext planeLift_planeProj] at h1
  have h2 := hasMFDerivAt_unique (hasMFDerivAt_val x) h1
  intro v v' hv
  refine dVal_injective x ?_
  have hv1 := congrArg (fun D => D v) h2
  have hv2 := congrArg (fun D => D v') h2
  exact hv1.trans ((congrArg (fderiv ℝ planeLift (planeProj x.1)) hv).trans hv2.symm)

theorem contMDiff_planeProj :
    ContMDiff (𝓡∂ 2) (𝓡 2) ∞ fun y : Hemi => planeProj y.1 := fun x =>
  ContMDiffAt.comp (g := planeProj) (f := fun y : Hemi => (y.1 : E4)) x
    (contDiffAt_planeProj (denom_hemi_pos x).ne').contMDiffAt
    ((contMDiff_coe_sphere (E := E4) (n := 3)).comp isImmersion_val.contMDiff x)

/-- The orientation of the hemisphere pulled back from the plane. -/
def hemiOrientation : Manifold.Orientation (𝓡∂ 2) Hemi :=
  (Manifold.Orientation.euclidean 2).comap (fun y : Hemi => planeProj y.1)
    (contMDiff_planeProj.of_le (by simp)) fun x => by
      rw [(hasMFDerivAt_planeProj x).mfderiv]
      exact ⟨dProj_injective x,
        (LinearMap.injective_iff_surjective (f := (dProj x : E2 →ₗ[ℝ] E2))).1 (dProj_injective x)⟩

/-- At a point of the boundary, the differential of the projection in terms of that of the
inclusion. -/
theorem dProj_apply (x : Hemi) (hx : (x.1 : E4) 2 = 0) (v : E2) (i : Fin 2) :
    dProj x v i = dVal x v i.castSucc.castSucc - dVal x v 2 * (x.1 : E4) i.castSucc.castSucc := by
  have hd : 1 + (x.1 : E4) 2 ≠ 0 := (denom_hemi_pos x).ne'
  have hF := ((contDiffAt_planeProj hd).differentiableAt (by simp)).hasFDerivAt
  have h1 := (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).hasFDerivAt.comp (x.1 : E4) hF
  let P : Fin 4 → E4 →L[ℝ] ℝ := fun j => EuclideanSpace.proj j
  have h2 : HasFDerivAt (fun p : E4 => (1 + p 2)⁻¹ * p i.castSucc.castSucc)
      ((1 + (x.1 : E4) 2)⁻¹ • P i.castSucc.castSucc +
        (x.1 : E4) i.castSucc.castSucc • ((-((1 + (x.1 : E4) 2) ^ 2)⁻¹) • P 2)) (x.1 : E4) :=
    (((hasDerivAt_inv hd).comp_hasFDerivAt (x.1 : E4)
      ((P 2).hasFDerivAt.const_add 1)).mul (P i.castSucc.castSucc).hasFDerivAt)
  have h3 : (EuclideanSpace.proj i : E2 →L[ℝ] ℝ) ∘ planeProj =
      fun p : E4 => (1 + p 2)⁻¹ * p i.castSucc.castSucc := by
    funext p
    fin_cases i <;> simp [planeProj]
  rw [h3] at h1
  have h := congrArg (fun D : E4 →L[ℝ] ℝ => D (dVal x v)) (h1.unique h2)
  simp [P, hx] at h
  simp only [dProj, ContinuousLinearMap.comp_apply]
  rw [h]
  ring

theorem dVal_two (x : Hemi) (hx : (x.1 : E4) 2 = 0) (v : E2) :
    dVal x v 2 = 4 * (‖phi (idx x) x.1.1‖ ^ 2 + 4)⁻¹ * v 0 := by
  set b := idx x with hb
  set w := phi b x.1.1 with hw
  have hw0 : w 0 = 0 := by
    show 2 * x.1.1 2 / (1 - sg b * x.1.1 0) = 0
    rw [hx]; simp
  have hpos : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  have hq : DifferentiableAt ℝ (fun u : E2 => (‖u‖ ^ 2 + 4)⁻¹) w :=
    (((contDiff_norm_sq ℝ (n := ∞)).add contDiff_const).differentiable (by simp) w).inv hpos
  let P : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have h2 := (P.hasFDerivAt (x := w)).const_mul 4 |>.mul hq.hasFDerivAt
  have h1 := (EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).hasFDerivAt.comp w
    ((contDiff_psi b).differentiable (by simp) w).hasFDerivAt
  have h3 : (EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ) ∘ psi b =
      fun u : E2 => 4 * P u * (‖u‖ ^ 2 + 4)⁻¹ := by
    funext u
    simp [psi_two, P, div_eq_mul_inv]
  rw [h3] at h1
  have h := congrArg (fun D : E2 →L[ℝ] ℝ => D v) (h1.unique h2)
  simp [P, hw0] at h
  show fderiv ℝ (psi b) w v 2 = _
  rw [h]
  ring

theorem dVal_tangent (x : Hemi) (v : E2) : ⟪(x.1 : E4), dVal x v⟫_ℝ = 0 := by
  set b := idx x with hb
  have hd := ((contDiff_psi b).differentiable (by simp) (phi b x.1.1)).hasFDerivAt
  have h1 := hd.inner ℝ hd
  have h2 : HasFDerivAt (fun u => ⟪psi b u, psi b u⟫_ℝ) (0 : E2 →L[ℝ] ℝ) (phi b x.1.1) := by
    have h : (fun u => ⟪psi b u, psi b u⟫_ℝ) = fun _ => (1 : ℝ) := by
      funext u
      rw [real_inner_self_eq_norm_sq, psi_norm, one_pow]
    rw [h]
    exact hasFDerivAt_const _ _
  have h := congrArg (fun D : E2 →L[ℝ] ℝ => D v) (h1.unique h2)
  simp [fderivInnerCLM_apply, real_inner_comm] at h
  rw [psi_phi b (norm_eq_of_mem_sphere x.1) x.2.1 (ne_pole_idx x)] at h
  show ⟪(x.1 : E4), fderiv ℝ (psi b) (phi b x.1.1) v⟫_ℝ = 0
  linarith

theorem mfderiv_coe_comp_val (x : Hemi) (v : E2) :
    (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) x.1
      (mfderiv (𝓡∂ 2) (𝓡 3) (fun y : Hemi => y.1) x v) : E4) = dVal x v := by
  have h := mfderiv_comp (I := 𝓡∂ 2) (I' := 𝓡 3) (I'' := 𝓘(ℝ, E4)) x
    (((contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞)) x.1).mdifferentiableAt (by simp))
    ((isImmersion_val.contMDiff x).mdifferentiableAt (by simp))
  have h' := (hasMFDerivAt_val x).mfderiv
  exact (congrArg (fun D => D v) (h.symm.trans h'))

/-- The velocity in `ℝ⁴` of a curve of the sphere. -/
theorem mfderiv_coe_comp_curve (f : ℝ → S3) (t : ℝ) (hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) f t) :
    (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (f t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ)) : E4) = deriv (fun s => (f s : E4)) t := by
  have h := (HasMFDerivAt.comp t
    (((contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞)) (f t)).mdifferentiableAt
      (by simp)).hasMFDerivAt hf.hasMFDerivAt).mfderiv
  rw [mfderiv_eq_fderiv] at h
  exact (congrArg (fun D => D (1 : ℝ)) h).symm

theorem mfderiv_coe_comp_unknot (i : Fin 1) (t : ℝ) :
    (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (unknot i t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (unknot i) t (1 : ℝ)) : E4) =
      WithLp.toLp 2 ![-Real.sin t, Real.cos t, 0, 0] :=
  (mfderiv_coe_comp_curve _ t ((unknot.contMDiff i t).mdifferentiableAt (by simp))).trans
    (deriv_knot_exp t)

/-- A basis whose first vector has negative height and whose second has the velocity of the great
circle is positive for the orientation pulled back from the plane. -/
theorem hemiOrientation_eq (x : Hemi) (t : ℝ) (b : Basis (Fin 2) ℝ E2)
    (hx : x.1 = knot (Circle.exp t)) (h0 : dVal x (b 0) 2 < 0)
    (h1 : dVal x (b 1) = WithLp.toLp 2 ![-Real.sin t, Real.cos t, 0, 0]) :
    (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
      hemiOrientation.toFun x := by
  have hx' : (x.1 : E4) = WithLp.toLp 2 ![Real.cos t, Real.sin t, 0, 0] := by rw [hx, knot_exp]
  have hx2 : (x.1 : E4) 2 = 0 := by rw [hx']; simp
  have htan : Real.cos t * dVal x (b 0) 0 + Real.sin t * dVal x (b 0) 1 = 0 := by
    have h := dVal_tangent x (b 0)
    rw [hx', PiLp.inner_apply, Fin.sum_univ_four] at h
    simp at h
    linarith
  obtain ⟨A, hA, hA'⟩ := Manifold.Orientation.preserves_comap (Manifold.Orientation.euclidean 2)
    (fun y : Hemi => planeProj y.1) (contMDiff_planeProj.of_le (by simp)) (fun y => by
      rw [(hasMFDerivAt_planeProj y).mfderiv]
      exact ⟨dProj_injective y,
        (LinearMap.injective_iff_surjective (f := (dProj y : E2 →ₗ[ℝ] E2))).1
          (dProj_injective y)⟩) x
  let L : E2 ≃ₗ[ℝ] E2 := A
  have hL : ∀ v, L v = dProj x v := fun v =>
    (hA v).trans (congrArg (fun D => D v) (hasMFDerivAt_planeProj x).mfderiv)
  have hdet : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (b.map L) := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, Basis.map_apply]
    simp only [hL]
    rw [dProj_apply x hx2, dProj_apply x hx2, dProj_apply x hx2, dProj_apply x hx2, h1, hx']
    simp
    have hc := Real.cos_sq_add_sin_sq t
    nlinarith
  have hmap : (b.map L).orientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation :=
    ((Basis.orientation_eq_iff_det_pos _ _).2 hdet).symm
  have key : _root_.Orientation.map (Fin (finrank ℝ E2)) L
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
      _root_.Orientation.reindex ℝ E2 (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := by
    rw [← Basis.orientation_map, ← hmap, ← Basis.orientation_reindex]
    congr 1
  refine (_root_.Orientation.map (Fin (finrank ℝ E2)) L).injective (key.trans ?_)
  exact hA'.symm.trans (Manifold.Orientation.reindex_finCongr_self (n := finrank ℝ E2) _ _)

theorem ptOne_eq : ptOne.1 = knot (Circle.exp 0) := by
  apply Subtype.ext
  rw [knot_exp]
  refine E4_ext ?_ ?_ ?_ ?_ <;> simp [ptOne, ofCoords]

/-- At the point `(1, 0, 0, 0)` of the edge there is a frame whose first vector is outward and
whose second is the velocity of the great circle. -/
theorem exists_edge_basis : ∃ b : Basis (Fin 2) ℝ E2,
    (ptOne ∈ (𝓡∂ 2).boundary Hemi ∧ b 0 0 < 0) ∧ dVal ptOne (b 0) 2 < 0 ∧
      dVal ptOne (b 1) = WithLp.toLp 2 ![-Real.sin 0, Real.cos 0, 0, 0] := by
  have hx2 : (ptOne.1 : E4) 2 = 0 := by simp [ptOne, ofCoords]
  let P : E4 →ₗ[ℝ] E2 :=
    { toFun := fun v => WithLp.toLp 2 ![v 1, v 2]
      map_add' := fun u v => E2_ext (by simp) (by simp)
      map_smul' := fun c v => E2_ext (by simp) (by simp) }
  have hzero : ∀ v, dVal ptOne v 0 = 0 ∧ dVal ptOne v 3 = 0 := by
    intro v
    refine ⟨?_, ?_⟩
    · have h := dVal_tangent ptOne v
      rw [ptOne_eq, knot_exp, PiLp.inner_apply, Fin.sum_univ_four] at h
      simpa using h
    · have h := mfderiv_val_three ptOne v
      rwa [(hasMFDerivAt_val ptOne).mfderiv] at h
  have hinj : Function.Injective (P ∘ₗ (dVal ptOne : E2 →ₗ[ℝ] E4)) := by
    intro u v huv
    have h1 := congrArg (fun w : E2 => w 0) huv
    have h2 := congrArg (fun w : E2 => w 1) huv
    simp [P] at h1 h2
    exact dVal_injective ptOne (E4_ext ((hzero u).1.trans (hzero v).1.symm) h1 h2
      ((hzero u).2.trans (hzero v).2.symm))
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hinj (EuclideanSpace.single 0 1)
  have hv1 : dVal ptOne v 1 = 1 := by simpa [P] using congrArg (fun w : E2 => w 0) hv
  have hv2 : dVal ptOne v 2 = 0 := by simpa [P] using congrArg (fun w : E2 => w 1) hv
  have hv0 : v 0 = 0 := by
    have h := dVal_two ptOne hx2 v
    rw [hv2] at h
    have hc : (0 : ℝ) < 4 * (‖phi (idx ptOne) ptOne.1.1‖ ^ 2 + 4)⁻¹ := by positivity
    exact (mul_eq_zero.1 h.symm).resolve_left hc.ne'
  have hli : LinearIndependent ℝ ![-EuclideanSpace.single (0 : Fin 2) (1 : ℝ), v] := by
    refine LinearIndependent.pair_iff.2 fun s u hsu => ?_
    have hs0 := congrArg (fun w : E2 => w 0) hsu
    simp [hv0] at hs0
    subst hs0
    simp at hsu
    rcases hsu with hu | hu
    · exact ⟨rfl, hu⟩
    · rw [hu] at hv1; simp at hv1
  let b : Basis (Fin 2) ℝ E2 := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb : ∀ i, b i = ![-EuclideanSpace.single (0 : Fin 2) (1 : ℝ), v] i := fun i => by
    simp [b]
  refine ⟨b, ⟨by rw [boundary_hemi]; exact hx2, by rw [hb]; simp⟩, ?_, ?_⟩
  · rw [dVal_two ptOne hx2, hb]
    simp
    positivity
  · rw [hb]
    refine E4_ext ?_ ?_ ?_ ?_ <;> simp [(hzero v).1, (hzero v).2, hv1, hv2]

/-- A small circle around the centre `(0, 0, 1, 0)` of the hemisphere, as a circle of `ℝ⁴`. -/
def innerCurve (z : Circle) : E4 :=
  (3 / 5 * (z : ℂ).re) • e 0 + (3 / 5 * (z : ℂ).im) • e 1 + (4 / 5 : ℝ) • e 2

theorem innerCurve_apply (z : Circle) (i : Fin 4) :
    innerCurve z i = ![3 / 5 * (z : ℂ).re, 3 / 5 * (z : ℂ).im, 4 / 5, 0] i := by
  fin_cases i <;> simp [innerCurve, e]

theorem norm_innerCurve (z : Circle) : ‖innerCurve z‖ = 1 := by
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hz
  have h : ‖innerCurve z‖ ^ 2 = 1 := by
    rw [norm_sq_E4]
    simp [innerCurve_apply]
    linear_combination (9 / 25 : ℝ) * hz
  nlinarith [norm_nonneg (innerCurve z)]

theorem contMDiff_innerCurve : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ innerCurve := by
  have h : ContDiff ℝ ∞ fun w : ℂ =>
      (3 / 5 * w.re) • e 0 + (3 / 5 * w.im) • e 1 + (4 / 5 : ℝ) • e 2 :=
    (((contDiff_const.mul Complex.reCLM.contDiff).smul contDiff_const).add
      ((contDiff_const.mul Complex.imCLM.contDiff).smul contDiff_const)).add contDiff_const
  exact h.contMDiff.comp (contMDiff_coe_sphere (E := ℂ) (n := 1))

/-- The small circle, in the hemisphere. -/
def innerCircle : C(Circle, Hemi) :=
  ⟨fun z => ⟨⟨innerCurve z, mem_sphere_zero_iff_norm.2 (norm_innerCurve z)⟩,
      by show innerCurve z 3 = 0; simp [innerCurve_apply],
      by show 0 ≤ innerCurve z 2; simp [innerCurve_apply]; norm_num⟩,
    (contMDiff_innerCurve.continuous.subtype_mk _).subtype_mk _⟩

theorem contMDiff_innerCircle : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ innerCircle := by
  have hsrc : ∀ z, (innerCircle z).1.1 ≠ pole true := fun z h => by
    have := congrArg (fun v : E4 => v 2) h
    simp [innerCircle, innerCurve_apply, pole, e] at this
  intro z
  refine contMDiffAt_iff_target.2 ⟨innerCircle.continuous.continuousAt, ?_⟩
  · have hd : 1 - sg (idx (innerCircle z)) * innerCurve z 0 ≠ 0 := denom_ne (innerCircle z)
    show ContMDiffAt (𝓡 1) 𝓘(ℝ, E2) ∞ (phi (idx (innerCircle z)) ∘ innerCurve) z
    exact ContMDiffAt.comp (g := phi _) z (contDiffAt_phi _ hd).contMDiffAt (contMDiff_innerCurve z)

theorem mfderiv_innerCircle_injective (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) (𝓡∂ 2) innerCircle z) := by
  let L : E4 →L[ℝ] ℂ := (5 / 3 : ℝ) • Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (0 : Fin 4)).prod (EuclideanSpace.proj (1 : Fin 4)))
  have hL : (fun w : Circle => (w : ℂ)) = fun w => L (innerCircle w).1.1 := by
    funext w
    apply Complex.ext <;> simp [L, innerCircle, innerCurve_apply] <;> ring
  have h1 := (L.hasMFDerivAt.comp (innerCircle z) (hasMFDerivAt_val (innerCircle z))).comp z
    ((contMDiff_innerCircle z).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := h1
  rw [show ((⇑L ∘ fun y : Hemi => (y.1 : E4)) ∘ innerCircle) = fun w : Circle => (w : ℂ) from
    hL.symm] at h2
  intro u v huv
  refine mfderiv_coe_sphere_injective (E := ℂ) (n := 1) z ?_
  show mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) z u =
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) z v
  rw [h2.mfderiv]
  exact congrArg (L.comp (dVal (innerCircle z))) huv

/-- The great-circle arc from the small circle in the direction `(0, 0, 0, 1)`. -/
def lift (c : ℝ) (w : Circle × ℝ) : S3 :=
  ⟨Real.cos (c * w.2) • innerCurve w.1 + Real.sin (c * w.2) • e 3, by
    have hn := norm_sq_E4 (innerCurve w.1)
    rw [norm_innerCurve] at hn
    simp [innerCurve_apply] at hn
    have h : ‖Real.cos (c * w.2) • innerCurve w.1 + Real.sin (c * w.2) • e 3‖ ^ 2 = 1 := by
      rw [norm_sq_E4]
      simp [innerCurve_apply, e]
      linear_combination (-(Real.cos (c * w.2)) ^ 2) * hn + Real.sin_sq_add_cos_sq (c * w.2)
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (Real.cos (c * w.2) • innerCurve w.1 + Real.sin (c * w.2) • e 3)]⟩

theorem contMDiff_lift (c : ℝ) : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (lift c) := by
  have hc : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun w : Circle × ℝ => f (c * w.2) :=
    fun hf => (hf.comp (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_snd
  exact (((hc Real.contDiff_cos).smul (contMDiff_innerCurve.comp contMDiff_fst)).add
    ((hc Real.contDiff_sin).smul contMDiff_const)).codRestrict_sphere _

theorem lift_zero (c : ℝ) (z : Circle) : lift c (z, 0) = (innerCircle z).1 := by
  apply Subtype.ext
  simp [lift, innerCircle]

/-- The small circle leaves the disc transversally along the arc. -/
theorem velocity_lift_notMem {c : ℝ} (hc : c ≠ 0) (z : Circle) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => lift c (z, t)) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) ∉
      range fun v => (mfderiv (𝓡∂ 2) (𝓡 3) (fun y : Hemi => y.1) (innerCircle z) v :
        EuclideanSpace ℝ (Fin 3)) := by
  rintro ⟨v, hv⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => lift c (z, t)) 0 :=
    ((contMDiff_lift c).comp (contMDiff_const.prodMk contMDiff_id) 0).mdifferentiableAt (by simp)
  have h' := (mfderiv_coe_comp_curve (fun t => lift c (z, t)) 0 h1).symm
  have hd : HasDerivAt (fun t : ℝ => (lift c (z, t) : E4)) (c • e 3) 0 := by
    have hid : HasDerivAt (fun t : ℝ => c * t) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    have := (hid.cos.smul_const (innerCurve z)).add (hid.sin.smul_const (e 3))
    exact (this.congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => rfl)
  have h3 : (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) (innerCircle z).1
      (mfderiv (𝓡∂ 2) (𝓡 3) (fun y : Hemi => y.1) (innerCircle z) v) : E4) = c • e 3 := by
    rw [← hd.deriv, h', ← hv]
    exact congrArg (fun p : S3 => (mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) p
      (mfderiv (𝓡∂ 2) (𝓡 3) (fun y : Hemi => y.1) (innerCircle z) v) : E4)) (lift_zero c z).symm
  have h4 : dVal (innerCircle z) v 3 = 0 := by
    have := mfderiv_val_three (innerCircle z) v
    rwa [(hasMFDerivAt_val _).mfderiv] at this
  rw [(mfderiv_coe_comp_val (innerCircle z) v).symm.trans h3] at h4
  simp [e] at h4
  exact hc h4

theorem lift_notMem_hemi {z : Circle} {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    lift 1 (z, t) ∉ range fun y : Hemi => y.1 := by
  rintro ⟨y, hy⟩
  have h := y.2.1
  rw [show y.1 = lift 1 (z, t) from hy] at h
  simp [lift, innerCurve_apply, e] at h
  exact (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.two_le_pi])).ne' h

/-- The 3-sphere with its standard orientation. -/
abbrev sphereThree : BordismB.ClosedOrientedManifold 3 :=
  { carrier := S3, orientation := Manifold.sphereOrientation 3 }

/-- The Hopf link: the great circle and its partner. -/
theorem exists_hopf : ∃ L : Knot.Link (𝓡 3) S3 2,
    (∀ t, L 0 t = knot (Circle.exp t)) ∧ ∀ t, L 1 t = partner (Circle.exp t) := by
  have hp : ∀ t : ℝ, (partner (Circle.exp t) : E4) = Real.cos t • e 2 + Real.sin t • e 3 := by
    intro t
    simp [partner, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hcd : ContDiff ℝ ∞ fun t : ℝ => Real.cos t • e 2 + Real.sin t • e 3 :=
    (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => partner (Circle.exp t) := by
    have h := (hcd.contMDiff).codRestrict_sphere (n := 3) fun t => by
      rw [← hp]; exact (partner (Circle.exp t)).2
    refine h.congr fun t => Subtype.ext ?_
    simp [hp]
  refine ⟨
    { toFun := fun i t => if i = 0 then knot (Circle.exp t) else partner (Circle.exp t)
      contMDiff' := fun i => ?_
      periodic' := fun i t => ?_
      mfderiv_ne_zero' := fun i t => ?_
      injective' := fun i j s t h => ?_ }, fun t => rfl, fun t => rfl⟩
  · fin_cases i
    · exact (isSmoothEmbedding_knot.comp_circleExp (by simp)).1
    · exact hs
  · have h := Circle.periodic_exp t
    fin_cases i <;> simp [h]
  · fin_cases i
    · exact (isSmoothEmbedding_knot.comp_circleExp (by simp)).2.2.1 t
    · intro h0
      have h0' : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => partner (Circle.exp t)) t = 0 := h0
      have h' := mfderiv_coe_comp_curve (fun t : ℝ => partner (Circle.exp t)) t
        ((hs t).mdifferentiableAt (by simp))
      rw [h0', funext hp] at h'
      have hd : HasDerivAt (fun t : ℝ => Real.cos t • e 2 + Real.sin t • e 3)
          (-Real.sin t • e 2 + Real.cos t • e 3) t :=
        ((Real.hasDerivAt_cos t).smul_const (e 2)).add ((Real.hasDerivAt_sin t).smul_const (e 3))
      rw [hd.deriv] at h'
      replace h' : -Real.sin t • e 2 + Real.cos t • e 3 = (0 : E4) := h'.symm.trans (map_zero _)
      have h2 := congrArg (fun v : E4 => v 2) h'
      have h3 := congrArg (fun v : E4 => v 3) h'
      simp [e] at h2 h3
      have := Real.sin_sq_add_cos_sq t
      rw [h2, h3] at this
      norm_num at this
  · fin_cases i <;> fin_cases j <;> simp at h ⊢
    · exact (isSmoothEmbedding_knot.comp_circleExp (by simp)).2.2.2 s t h
    · exact partner_notMem_range_knot _ ⟨_, h⟩
    · exact partner_notMem_range_knot _ ⟨_, h.symm⟩
    · obtain ⟨m, hm⟩ : ∃ m : ℤ, s = t + m * (2 * Real.pi) := by
        refine Circle.exp_eq_exp.1 (Circle.ext ?_)
        have h' := congrArg (fun p : S3 => (p : E4)) h
        have h2 := congrArg (fun v : E4 => v 2) h'
        have h3 := congrArg (fun v : E4 => v 3) h'
        simp [hp, e] at h2 h3
        apply Complex.ext <;>
          simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, h2, h3]
      exact ⟨m, by linarith⟩

end SeifertSurface.GreatCircleDisc

end
