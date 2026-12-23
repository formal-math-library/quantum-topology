/-
The flat disc pushed into the 4-ball, and the band with half a twist has no normal field.
-/
import Canon.Knot.Stereographic
import Canon.Lemmas.Knot.SeifertMatrixDisc
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.SurfaceTangentCone
import Canon.Lemmas.Knot.HalfTwistBand
import Canon.Lemmas.Knot.TwoSidedPushOff

/-!
# Facts for the examples of spanning surfaces

* `Knot.planeDisc_cone`, `Knot.planeDisc_cone_strict`: the positive tangent cone of the flat disc
  at a boundary point.
* `Knot.discDepth`: the depth function `(1 - |x|²) / 2` of the flat disc, and its derivative.
* `Knot.not_exists_normal_halfTwistBand`: the band with half a twist has no continuous unit normal
  field.
* `Knot.norm_smul_stereoInv`: the norm of a radial push of a point of the sphere.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- The plane circle point as a point of the flat disc. -/
theorem unknotCurve_mem_planeDisc (t : ℝ) : unknotCurve t ∈ planeDisc :=
  ⟨rfl, le_of_eq (Real.cos_sq_add_sin_sq t)⟩

/-- At a boundary point of the flat disc the vectors of the positive tangent cone are horizontal
and do not point outwards. -/
theorem planeDisc_cone {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ posTangentConeAt planeDisc (unknotCurve t)) :
    w 2 = 0 ∧ Real.cos t * w 0 + Real.sin t * w 1 ≤ 0 := by
  have hx := fun i : Fin 3 => (EuclideanSpace.proj i :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := unknotCurve t)
  refine ⟨fderiv_eq_zero_of_mem_tangentConeAt (hx 2)
    (eventually_mem_nhdsWithin.mono fun x hx => by
      show x 2 = unknotCurve t 2
      rw [hx.1]; rfl) (posTangentConeAt_subset_tangentConeAt hw), ?_⟩
  have hg := (((hx 0).pow 2).add ((hx 1).pow 2)).const_sub 1
  have h := fderiv_nonneg_of_mem_posTangentConeAt hg
    (show (1 : ℝ) - (unknotCurve t 0 ^ 2 + unknotCurve t 1 ^ 2) = 0 by
      show (1 : ℝ) - (Real.cos t ^ 2 + Real.sin t ^ 2) = 0
      rw [Real.cos_sq_add_sin_sq]; norm_num)
    (fun x hx => by
      show 0 ≤ (1 : ℝ) - (x 0 ^ 2 + x 1 ^ 2)
      linarith [hx.2]) hw
  simp [unknotCurve] at h
  linarith

/-- A vector of the positive tangent cone of the flat disc at a boundary point that is not tangent
to the circle points strictly inwards. -/
theorem planeDisc_cone_strict {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)} {i : Fin 1}
    (hw : w ∈ posTangentConeAt planeDisc (unknotCurve t))
    (hne : ∀ c : ℝ, w ≠ c • deriv (unknot i) t) : Real.cos t * w 0 + Real.sin t * w 1 < 0 := by
  obtain ⟨h2, h⟩ := planeDisc_cone hw
  refine lt_of_le_of_ne h fun h0 => hne (-Real.sin t * w 0 + Real.cos t * w 1) ?_
  rw [deriv_unknot]
  ext j
  fin_cases j
  · show w 0 = (-Real.sin t * w 0 + Real.cos t * w 1) * -Real.sin t
    linear_combination Real.cos t * h0 - w 0 * Real.cos_sq_add_sin_sq t
  · show w 1 = (-Real.sin t * w 0 + Real.cos t * w 1) * Real.cos t
    linear_combination Real.sin t * h0 - w 1 * Real.cos_sq_add_sin_sq t
  · show w 2 = (-Real.sin t * w 0 + Real.cos t * w 1) * 0
    rw [h2, mul_zero]

/-- The inward radial vector is in the positive tangent cone of the flat disc. -/
theorem neg_unknotCurve_mem_cone (t : ℝ) :
    -unknotCurve t ∈ posTangentConeAt planeDisc (unknotCurve t) := by
  refine mem_posTangentConeAt_of_segment_subset ?_
  rw [add_neg_cancel]
  exact convex_planeDisc.segment_subset (unknotCurve_mem_planeDisc t) zero_mem_planeDisc

/-- The inward radial vector is not tangent to the circle. -/
theorem neg_unknotCurve_ne_smul (i : Fin 1) (t c : ℝ) :
    -unknotCurve t ≠ c • deriv (unknot i) t := by
  intro h
  rw [deriv_unknot] at h
  have h0 : -Real.cos t = c * -Real.sin t :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : -Real.sin t = c * Real.cos t :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have : (1 : ℝ) = 0 := by
    linear_combination -Real.cos_sq_add_sin_sq t - Real.cos t * h0 - Real.sin t * h1
  norm_num at this

/-- The depth function `(1 - |x|²) / 2`. -/
def discDepth (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (1 - x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) / 2

/-- The depth function is smooth. -/
theorem contDiff_discDepth : ContDiff ℝ ∞ discDepth := by
  have h := fun i : Fin 3 =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff (n := (∞ : WithTop ℕ∞))
  exact (((contDiff_const.sub ((h 0).pow 2)).sub ((h 1).pow 2)).sub ((h 2).pow 2)).div_const 2

/-- The derivative of the depth function on the unit circle of the plane `z = 0`. -/
theorem fderiv_discDepth_unknotCurve (t : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ discDepth (unknotCurve t) w = -(Real.cos t * w 0 + Real.sin t * w 1) := by
  have hx := fun i : Fin 3 => (EuclideanSpace.proj i :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt (x := unknotCurve t)
  have h := ((((hasFDerivAt_const (1 : ℝ) (unknotCurve t)).sub ((hx 0).pow 2)).sub
    ((hx 1).pow 2)).sub ((hx 2).pow 2)).mul_const (2 : ℝ)⁻¹
  have h' : HasFDerivAt discDepth _ (unknotCurve t) := h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => div_eq_mul_inv _ _)
  rw [h'.fderiv]
  simp [unknotCurve]
  ring

/-- The depth function is positive and below one on the disc off its boundary circle. -/
theorem discDepth_mem_Ioo {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ planeDisc \ unknot.carrier) :
    0 < discDepth p ∧ discDepth p < 1 := by
  obtain ⟨⟨h2, h1⟩, hc⟩ := hp
  rw [carrier_unknot] at hc
  have hne : p 0 ^ 2 + p 1 ^ 2 ≠ 1 := fun h => hc ⟨h, h2⟩
  have hlt := lt_of_le_of_ne h1 hne
  unfold discDepth
  rw [h2]
  constructor <;> nlinarith

/-- The depth function vanishes on the circle. -/
theorem discDepth_eq_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ unknot.carrier) :
    discDepth p = 0 := by
  rw [carrier_unknot] at hp
  obtain ⟨h1, h2⟩ := hp
  unfold discDepth
  rw [h2]
  linarith

/-- The radial push of a point of the sphere by `f ≤ 1` has norm `1 - f`. -/
theorem norm_smul_stereoInv {f : ℝ} (hf : f ≤ 1) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(1 - f) • (stereoInv x : EuclideanSpace ℝ (Fin 4))‖ = 1 - f := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    mem_sphere_zero_iff_norm.1 (stereoInv x).2, mul_one]

/-- A radial push determines the depth and the point. -/
theorem eq_of_smul_stereoInv_eq {f f' : ℝ} (hf : f < 1) (hf' : f' < 1)
    {x y : EuclideanSpace ℝ (Fin 3)}
    (h : (1 - f) • (stereoInv x : EuclideanSpace ℝ (Fin 4)) =
      (1 - f') • (stereoInv y : EuclideanSpace ℝ (Fin 4))) : f = f' ∧ x = y := by
  have hn := congrArg norm h
  rw [norm_smul_stereoInv hf.le, norm_smul_stereoInv hf'.le] at hn
  have e : f = f' := by linarith
  subst e
  exact ⟨rfl, stereoInv_injective (Subtype.ext (smul_right_injective _ (by linarith : (1 - f) ≠ 0)
    h))⟩

/-- The band with half a twist has no continuous field of unit vectors orthogonal to its tangent
cones: it has only one side. -/
theorem not_exists_normal_halfTwistBand :
    ¬ ∃ ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContinuousOn ν halfTwistBand ∧
      (∀ p ∈ halfTwistBand, ‖ν p‖ = 1) ∧
      ∀ p ∈ halfTwistBand, ∀ w ∈ tangentConeAt ℝ halfTwistBand p, inner ℝ (ν p) w = 0 := by
  rintro ⟨ν, hc, h1, ho⟩
  have hm := unknotCurve_mem_halfTwistBand
  have hint : ∀ p ∈ halfTwistBand \ {x | x ∈ halfTwistBand ∧ bandEdge x = 0},
      IsSurfaceAt halfTwistBand p := fun p hp =>
    isSurfaceAt_halfTwistBand hp.1 fun he => hp.2 ⟨hp.1, he⟩
  have hper : ∀ t, ν (unknotCurve (t + 2 * Real.pi)) = ν (unknotCurve t) := fun t => by
    rw [periodic_unknotCurve t]
  have h := normalAlong_eq_or_eq_neg (C := {x | x ∈ halfTwistBand ∧ bandEdge x = 0}) hint
    (fun p hp => isSurfaceWithEdgeAt_halfTwistBand hp.1 hp.2) hm
    contDiff_halfTwistNormal.continuous
    (hc.comp_continuous contDiff_unknotCurve.continuous hm)
    (fun t => ⟨norm_halfTwistNormal t, fun w hw => inner_halfTwistNormal_eq_zero t hw⟩)
    (fun t => ⟨h1 _ (hm t), fun w hw => ho _ (hm t) w hw⟩)
  simp only [Function.comp_apply] at h
  have hzero : halfTwistNormal (0 + 2 * Real.pi) = halfTwistNormal 0 := by
    rcases h with h | h
    · rw [← h, ← h, hper]
    · have := hper 0
      rw [h, h] at this
      exact neg_injective this
  rw [halfTwistNormal_add_two_pi] at hzero
  have hn := norm_halfTwistNormal 0
  have : halfTwistNormal 0 = 0 := by
    have h2 : (2 : ℝ) • halfTwistNormal 0 = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hzero]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [this, norm_zero] at hn
  exact zero_ne_one hn

end Knot
