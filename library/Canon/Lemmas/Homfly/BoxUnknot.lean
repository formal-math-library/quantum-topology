/-
The unknot over the centre of the standard box without marked points.
-/
import Canon.Homfly.SurfaceSkein
import Canon.Lemmas.Homfly.AxisStrands
import Canon.Lemmas.Homfly.Rectangle
import Canon.Lemmas.Knot.PlaneCurves
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The unknot of the `0`-box

A horizontal circle over the centre of the unit square, and the coordinate cube in which it is a
trivial loop beside the empty tangle.
-/

noncomputable section

namespace Homfly.BoxUnknot

open Set Knot.BallCurve Homfly.AxisStrands PlanarAlgebra
open scoped ContDiff

/-- The cube of edge `3/5` about the centre of the `0`-box. -/
def centreChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec (1 / 2) (1 / 2) 0 + (1 / 10 : ℝ) • p

lemma fderiv_centreChart (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ centreChart p = (1 / 10 : ℝ) • ContinuousLinearMap.id ℝ _ :=
  (((hasFDerivAt_id p).const_smul (1 / 10 : ℝ)).const_add _).fderiv

lemma contDiff_centreChart : ContDiff ℝ ∞ centreChart :=
  contDiff_const.add (contDiff_id.const_smul _)

lemma thickening_zero {p : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 ∈ Ioo (0 : ℝ) 1)
    (h1 : p 1 ∈ Ioo (0 : ℝ) 1) : p ∈ thickening (standardBox 0) := by
  rw [thickening, mem_preimage, standardBox_eq, Complex.interior_reProdIm, interior_Icc,
    interior_Icc]
  exact ⟨by simpa [shadow] using h0, by simpa [shadow] using h1⟩

/-- The cube about the centre of the box is an oriented cube over its interior. -/
theorem isChartIn_centreChart : IsChartIn (thickening (standardBox 0)) centreChart := by
  refine ⟨⟨contDiff_centreChart.contMDiff, fun p =>
    Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_, fun p _ q _ h => ?_⟩, ?_⟩
  · rw [fderiv_centreChart, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.det_smul]
    simp
  · simpa [centreChart] using h
  · rintro _ ⟨p, hp, rfl⟩
    have h0 := abs_le.1 (hp 0)
    have h1 := abs_le.1 (hp 1)
    refine thickening_zero ?_ ?_ <;> simp [centreChart] <;> constructor <;> linarith

/-- The unit circle of the horizontal plane. -/
def unitCircle (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s), 0]

lemma unitCircle_eq (s : ℝ) :
    unitCircle s = vec (Real.cos (2 * Real.pi * s)) (Real.sin (2 * Real.pi * s)) 0 :=
  toLp_eq_vec _ _ _

lemma contDiff_unitCircle : ContDiff ℝ ∞ unitCircle := by
  rw [funext unitCircle_eq]
  exact contDiff_vec (by fun_prop) (by fun_prop) contDiff_const

lemma deriv_unitCircle (s : ℝ) : deriv unitCircle s =
    vec (-(Real.sin (2 * Real.pi * s) * (2 * Real.pi))) (Real.cos (2 * Real.pi * s) * (2 * Real.pi))
      0 := by
  have h : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  rw [funext unitCircle_eq, (hasDerivAt_vec h.cos h.sin (hasDerivAt_const s (0 : ℝ))).deriv]
  congr 1
  ring

lemma deriv_loop (s : ℝ) :
    deriv (fun u => centreChart (unitCircle u)) s = (1 / 10 : ℝ) • deriv unitCircle s :=
  (((contDiff_unitCircle.differentiable (by simp)).differentiableAt.hasDerivAt.const_smul
    (1 / 10 : ℝ)).const_add _).deriv

lemma unknot_mem : IsSurfaceTangle (standardBox 0) ∅ ∅
    ⟨0, 1, Fin.elim0, fun _ => (fun s => centreChart (unitCircle s), fun _ => vertical)⟩ := by
  refine ⟨fun i => i.elim0, fun _ => ⟨contDiff_centreChart.comp contDiff_unitCircle,
    contDiff_const, fun s => ?_, fun _ => rfl, fun s => ⟨fun h => ?_, fun a h => ?_⟩⟩,
    fun i => i.elim0, fun j j' u hu u' hu' e => ⟨Subsingleton.elim (α := Fin 1) j j', ?_⟩,
    fun i => i.elim0, fun i => i.elim0, fun _ s => ?_, ?_, ?_, fun i => i.elim0⟩
  · have h : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
    simp only [unitCircle_eq, h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [deriv_loop, smul_eq_zero, deriv_unitCircle, ← vec_zero, vec_eq_iff] at h
    rcases h with h | ⟨h1, h2, -⟩
    · norm_num at h
    · have := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
      simp [Real.pi_ne_zero] at h1 h2
      simp [h1, h2] at this
  · rw [deriv_loop, smul_smul, deriv_unitCircle] at h
    have h2 := congrArg (fun p => p 2) h
    simp [vertical] at h2
  · simp only [centreChart, add_right_inj, unitCircle_eq] at e
    have e' := smul_right_injective _ (by norm_num : (1 / 10 : ℝ) ≠ 0) e
    refine Knot.PlaneCurve.roundCircle_injOn 0 one_ne_zero hu hu' (Complex.ext ?_ ?_)
    · simpa [Knot.PlaneCurve.roundCircle_re] using (vec_eq_iff.1 e').1
    · simpa [Knot.PlaneCurve.roundCircle_im] using (vec_eq_iff.1 e').2.1
  · have := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * s))
    have := abs_le.1 (Real.abs_sin_le_one (2 * Real.pi * s))
    refine thickening_zero ?_ ?_ <;> simp [centreChart, unitCircle_eq] <;> constructor <;> linarith
  · rw [image_empty]; exact range_eq_empty _
  · rw [image_empty]; exact range_eq_empty _

/-- The curves of the unknot. -/
def unknotCurves : FramedCurves :=
  ⟨0, 1, Fin.elim0, fun _ => (fun s => centreChart (unitCircle s), fun _ => vertical)⟩

/-- No curves at all. -/
def noCurves : FramedCurves :=
  ⟨0, 0, Fin.elim0, Fin.elim0⟩

lemma noCurves_mem : IsSurfaceTangle (standardBox 0) ∅ ∅ noCurves :=
  ⟨fun i => i.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0,
    fun i => i.elim0, fun j => j.elim0, by rw [image_empty]; exact range_eq_empty (ι := Fin 0) _,
    by rw [image_empty]; exact range_eq_empty (ι := Fin 0) _, fun i => i.elim0⟩

lemma noCurves_points : noCurves.points = ∅ :=
  (points_eq_empty_iff _).2 ⟨rfl, rfl⟩

lemma unknotCurves_points : unknotCurves.points =
    framedPointsOn (fun s => centreChart (unitCircle s)) (fun _ => vertical) univ := by
  ext q
  constructor
  · rintro (h | h) <;> obtain ⟨i, h⟩ := mem_iUnion.1 h
    exacts [i.elim0, h]
  · exact fun h => Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), h⟩)

/-- The unknot is the empty tangle with a trivial loop. -/
theorem unknotCurves_isLoop : ShowsPicture centreChart ∅ noCurves ∧
    ShowsPicture centreChart (framedPointsOn unitCircle (fun _ => vertical) univ) unknotCurves ∧
      AgreeOff centreChart noCurves unknotCurves := by
  have hin : ∀ s, unitCircle s ∈ Skein.standardBall := fun s k => by
    have := Real.abs_cos_le_one (2 * Real.pi * s)
    have := Real.abs_sin_le_one (2 * Real.pi * s)
    fin_cases k <;> simp [unitCircle] <;> linarith
  refine ⟨by simp [ShowsPicture, noCurves_points], ?_, ?_⟩
  · rw [ShowsPicture, unknotCurves_points]
    ext q
    constructor
    · rintro ⟨⟨s, -, a, e, b, ha, he, rfl⟩, -⟩
      refine ⟨(unitCircle s, a • deriv unitCircle s,
        (10 * e) • vertical + b • deriv unitCircle s),
        ⟨⟨s, mem_univ _, a, 10 * e, b, ha, by positivity, rfl⟩, hin s⟩, ?_⟩
      simp only [fderiv_centreChart, deriv_loop, _root_.smul_apply,
        ContinuousLinearMap.id_apply, smul_add, smul_smul]
      ring_nf
    · rintro ⟨_, ⟨⟨s, -, a, e, b, ha, he, rfl⟩, hs⟩, rfl⟩
      refine ⟨⟨s, mem_univ _, a, e / 10, b, ha, by positivity, ?_⟩, _, hs, rfl⟩
      simp only [fderiv_centreChart, deriv_loop, _root_.smul_apply,
        ContinuousLinearMap.id_apply, smul_add, smul_smul]
      ring_nf
  · rw [AgreeOff, noCurves_points, unknotCurves_points, empty_sdiff, eq_comm,
      eq_empty_iff_forall_notMem]
    rintro q ⟨⟨s, -, a, e, b, -, -, rfl⟩, hq⟩
    exact hq ⟨_, hin s, rfl⟩

end Homfly.BoxUnknot

end
