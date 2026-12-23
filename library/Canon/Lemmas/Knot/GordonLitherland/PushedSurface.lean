/-
The radial push of a surface into the ball and its sections.
-/
import Canon.Lemmas.Knot.GordonLitherland.EdgeChart
import Canon.Lemmas.Knot.GordonLitherland.StereoFrame

/-!
# The radial push of a surface

The push `x ↦ (1 - f x) • stereoInv x` has a smooth left inverse where `f < 1`, so it carries the
tangent cones of a surface onto those of the pushed surface.  A field `s` on `ℝ⁴` gives on `ℝ³`
its radial component `pushHeight` and the field `pushField` representing it on the images of
tangent vectors; `s` is normal to the pushed surface exactly where `pushField` is normal to the
surface.

## Main definitions

* `Knot.pushPoint`, `Knot.pullPoint`: the push and its left inverse.
* `Knot.pushHeight`, `Knot.pushField`: the two components of a field.

## Main results

* `Knot.mem_tangentConeAt_image_pushPoint_iff`: the tangent cones of the pushed surface.
* `Knot.eq_zero_iff_pushHeight_pushField`: the zeros of a field.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

noncomputable section

namespace Knot

/-- The radial push of depth `f`. -/
def pushPoint (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  (1 - f x) • (stereoInv x : EuclideanSpace ℝ (Fin 4))

/-- Radial projection to the sphere followed by the stereographic projection. -/
def pullPoint (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  stereoProj (‖y‖⁻¹ • y)

/-- The radial component along the push of a field on `ℝ⁴`. -/
def pushHeight (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪s (pushPoint f x), (stereoInv x : EuclideanSpace ℝ (Fin 4))⟫_ℝ

/-- The field on `ℝ³` that represents a field on `ℝ⁴` on the images of tangent vectors under the
differential of the push. -/
def pushField (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ j, ⟪s (pushPoint f x), fderiv ℝ (pushPoint f) x (EuclideanSpace.single j 1)⟫_ℝ •
    EuclideanSpace.single j 1

variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}
  {s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}

/-- The push is smooth. -/
theorem contDiff_pushPoint (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (pushPoint f) :=
  (contDiff_const.sub hf).smul contDiff_coe_stereoInv

/-- The differential of the push. -/
theorem fderiv_pushPoint (hf : ContDiff ℝ ∞ f) (x u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (pushPoint f) x u =
      (1 - f x) • fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x u -
        fderiv ℝ f x u • (stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
  have h : HasFDerivAt (pushPoint f) _ x :=
    ((hf.differentiable (by simp) x).hasFDerivAt.const_sub 1).fun_smul
      (contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt
  rw [h.fderiv]
  simp [sub_eq_add_neg]

/-- Radial projection followed by stereographic projection undoes the push. -/
theorem pullPoint_pushPoint {x : EuclideanSpace ℝ (Fin 3)} (hx : f x < 1) :
    pullPoint (pushPoint f x) = x := by
  have h : (0 : ℝ) < 1 - f x := by linarith
  have hn : ‖pushPoint f x‖ = 1 - f x := by
    rw [pushPoint, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos h]
  rw [pullPoint, hn, pushPoint, smul_smul, inv_mul_cancel₀ h.ne', one_smul, stereoProj_stereoInv]

/-- The left inverse is smooth at the pushed points. -/
theorem contDiffAt_pullPoint {x : EuclideanSpace ℝ (Fin 3)} (hx : f x < 1) :
    ContDiffAt ℝ ∞ pullPoint (pushPoint f x) := by
  have h : (0 : ℝ) < 1 - f x := by linarith
  have hn : ‖pushPoint f x‖ = 1 - f x := by
    rw [pushPoint, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos h]
  have hne : pushPoint f x ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hn
    linarith
  have hu : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) (pushPoint f x) :=
    ((contDiffAt_norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul contDiffAt_id
  have hval : ‖pushPoint f x‖⁻¹ • pushPoint f x = (stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
    rw [hn, pushPoint, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z j :=
    fun j => contDiff_euclidean.1 contDiff_id j
  have hp : ContDiffAt ℝ ∞ stereoProj (stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
    refine ((contDiffAt_const.sub (hc 3).contDiffAt).inv
      (sub_ne_zero.2 (stereoInv_apply_three_ne_one x).symm)).smul ?_
    refine (contDiff_euclidean.2 fun i => ?_).contDiffAt
    fin_cases i
    · exact hc 0
    · exact hc 1
    · exact hc 2
  rw [show pullPoint = stereoProj ∘ fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y from rfl]
  exact ContDiffAt.comp _ (by rw [hval]; exact hp) hu

/-- The differential of the left inverse undoes that of the push. -/
theorem fderiv_pullPoint_fderiv_pushPoint (hf : ContDiff ℝ ∞ f) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : f x < 1) (u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ pullPoint (pushPoint f x) (fderiv ℝ (pushPoint f) x u) = u := by
  have h : pullPoint ∘ pushPoint f =ᶠ[𝓝 x] id :=
    Filter.mem_of_superset ((isOpen_lt hf.continuous continuous_const).mem_nhds hx)
      fun y hy => pullPoint_pushPoint hy
  have hc := ((contDiffAt_pullPoint hx).differentiableAt (by simp)).hasFDerivAt.comp x
    (((contDiff_pushPoint hf).differentiable (by simp) x).hasFDerivAt)
  exact congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A u)
    (hc.unique ((hasFDerivAt_id x).congr_of_eventuallyEq h))

/-- The differential of the push is injective where the depth is below one. -/
theorem fderiv_pushPoint_injective (hf : ContDiff ℝ ∞ f) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : f x < 1) : Function.Injective (fderiv ℝ (pushPoint f) x) :=
  Function.LeftInverse.injective (fderiv_pullPoint_fderiv_pushPoint hf hx)

/-- The tangent cone of the pushed surface is the image of that of the surface. -/
theorem mem_tangentConeAt_image_pushPoint_iff (hf : ContDiff ℝ ∞ f)
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : ∀ y ∈ F, f y < 1) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ F) {w : EuclideanSpace ℝ (Fin 4)} :
    w ∈ tangentConeAt ℝ (pushPoint f '' F) (pushPoint f x) ↔
      ∃ u ∈ tangentConeAt ℝ F x, fderiv ℝ (pushPoint f) x u = w := by
  have hΦ := ((contDiff_pushPoint hf).differentiable (by simp) x).hasFDerivAt
  have hΨ := ((contDiffAt_pullPoint (hF x hx)).differentiableAt (by simp)).hasFDerivAt
  constructor
  · intro hw
    have hmaps : MapsTo pullPoint (pushPoint f '' F) F := by
      rintro _ ⟨y, hy, rfl⟩
      rwa [pullPoint_pushPoint (hF y hy)]
    refine ⟨fderiv ℝ pullPoint (pushPoint f x) w, ?_, ?_⟩
    · have h1 := (hΨ.hasFDerivWithinAt (s := pushPoint f '' F)).mapsTo_tangent_cone hw
      rw [pullPoint_pushPoint (hF x hx)] at h1
      exact tangentConeAt_mono hmaps.image_subset h1
    · have h2 : HasFDerivWithinAt (pushPoint f ∘ pullPoint)
          ((fderiv ℝ (pushPoint f) x).comp (fderiv ℝ pullPoint (pushPoint f x)))
          (pushPoint f '' F) (pushPoint f x) := by
        refine HasFDerivAt.comp_hasFDerivWithinAt _ ?_ hΨ.hasFDerivWithinAt
        rw [pullPoint_pushPoint (hF x hx)]
        exact hΦ
      have h3 : HasFDerivWithinAt (pushPoint f ∘ pullPoint)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) (pushPoint f '' F)
          (pushPoint f x) := by
        refine (hasFDerivWithinAt_id _ _).congr ?_ ?_
        · rintro _ ⟨y, hy, rfl⟩
          simp [pullPoint_pushPoint (hF y hy)]
        · simp [pullPoint_pushPoint (hF x hx)]
      exact h2.unique_on h3 hw
  · rintro ⟨u, hu, rfl⟩
    exact hΦ.hasFDerivWithinAt.mapsTo_tangent_cone hu

/-- The radial component is smooth. -/
theorem contDiff_pushHeight (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (pushHeight f s) :=
  (hs.comp (contDiff_pushPoint hf)).inner ℝ contDiff_coe_stereoInv

/-- The representing field is smooth. -/
theorem contDiff_pushField (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ (pushField f s) :=
  ContDiff.sum fun _ _ => ((hs.comp (contDiff_pushPoint hf)).inner ℝ
    (((contDiff_pushPoint hf).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).smul
      contDiff_const

/-- The defining property of the representing field. -/
theorem inner_pushField (x u : EuclideanSpace ℝ (Fin 3)) :
    ⟪pushField f s x, u⟫_ℝ = ⟪s (pushPoint f x), fderiv ℝ (pushPoint f) x u⟫_ℝ := by
  have hu : u = ∑ j, u j • (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin 3)) := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three]
  conv_rhs => rw [hu, map_sum, inner_sum]
  rw [pushField, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
  simp [mul_comm]

/-- The representing field in terms of the field. -/
theorem inner_pushField_eq (hf : ContDiff ℝ ∞ f) (x u : EuclideanSpace ℝ (Fin 3)) :
    ⟪pushField f s x, u⟫_ℝ =
      (1 - f x) * ⟪s (pushPoint f x),
          fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x u⟫_ℝ -
        pushHeight f s x * fderiv ℝ f x u := by
  rw [inner_pushField, fderiv_pushPoint hf, inner_sub_right, inner_smul_right, inner_smul_right,
    pushHeight]
  ring

/-- A field vanishes at a pushed point exactly where both components vanish. -/
theorem eq_zero_iff_pushHeight_pushField (hf : ContDiff ℝ ∞ f) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : f x < 1) :
    s (pushPoint f x) = 0 ↔ pushHeight f s x = 0 ∧ pushField f s x = 0 := by
  constructor
  · intro h
    simp [pushHeight, pushField, h]
  · rintro ⟨hb, hU⟩
    refine eq_zero_of_forall_inner_stereoFrame x ((real_inner_comm _ _).trans hb) fun u => ?_
    have h := inner_pushField_eq (s := s) hf x u
    rw [hU, inner_zero_left, hb, zero_mul, sub_zero, eq_comm, mul_eq_zero] at h
    exact (real_inner_comm _ _).trans (h.resolve_left (by linarith))

/-- A field is normal to the pushed surface exactly where its representing field is normal to the
surface. -/
theorem forall_inner_image_pushPoint_iff (hf : ContDiff ℝ ∞ f)
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : ∀ y ∈ F, f y < 1) :
    (∀ p ∈ pushPoint f '' F, ∀ w ∈ tangentConeAt ℝ (pushPoint f '' F) p, ⟪s p, w⟫_ℝ = 0) ↔
      ∀ x ∈ F, ∀ u ∈ tangentConeAt ℝ F x, ⟪pushField f s x, u⟫_ℝ = 0 := by
  constructor
  · intro h x hx u hu
    rw [inner_pushField]
    exact h _ (mem_image_of_mem _ hx) _
      ((mem_tangentConeAt_image_pushPoint_iff hf hF hx).2 ⟨u, hu, rfl⟩)
  · rintro h _ ⟨x, hx, rfl⟩ w hw
    obtain ⟨u, hu, rfl⟩ := (mem_tangentConeAt_image_pushPoint_iff hf hF hx).1 hw
    rw [← inner_pushField]
    exact h x hx u hu

end Knot
