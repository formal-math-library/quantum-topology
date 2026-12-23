/-
The circle left out by the twist of a crossing, as a knot, and the Jacobian of the twist.
-/
import Canon.Lemmas.Knot.CrossingTwist.Ball
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.Knot.TubeExistence

/-!
# The circle of the twist in a coordinate ball

## Main definitions

* `Knot.CrossingTwist.coreKnot`: the image of the circle in the ball, as a knot.

## Main results

* `Knot.CrossingTwist.det_fderiv_ballTwist_pos`: the twist in the ball preserves the orientation
  off the circle.
-/

open Set Function
open scoped ContDiff Topology Manifold

noncomputable section

namespace Knot.CrossingTwist

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ Skein.standardBall)
  (hdet : ∀ p, 0 < (fderiv ℝ φ p).det)

/-- The circle is run through by the coordinates around it. -/
theorem coreSet_eq_range : coreSet = range fun t : ℝ => tubeMap (t, 0) := by
  refine Subset.antisymm (fun p hp => ⟨Complex.arg (planeCoord p), ?_⟩) ?_
  · have hn : ‖planeCoord p‖ = 9 / 4 := by
      rw [Complex.norm_def, hp.2, show (81 / 16 : ℝ) = (9 / 4) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    show axisPoint _ _ = p
    conv_rhs => rw [← axisPoint_coords p, hp.1, ← Complex.norm_mul_exp_arg_mul_I (planeCoord p), hn]
    simp
  · rintro _ ⟨t, rfl⟩
    exact (tubeMap_mem_coreSet_iff (x := (t, (0 : ℂ))) (by simp)).2 rfl

/-- The centre line of the tube lies in the core. -/
theorem tubeMap_zero_mem (t : ℝ) : tubeMap (t, 0) ∈ coreSet :=
  coreSet_eq_range ▸ mem_range_self t

/-- The circle runs with nonzero velocity. -/
theorem deriv_tubeMap_zero_ne_zero (t : ℝ) : deriv (fun t : ℝ => tubeMap (t, 0)) t ≠ 0 := by
  intro h
  have hc : ContDiff ℝ ∞ fun t : ℝ => tubeMap (t, 0) :=
    contDiff_tubeMap.comp (contDiff_id.prodMk contDiff_const)
  have hd := ((contDiff_planeCoord.differentiable (by simp)) (tubeMap (t, 0))).hasFDerivAt
    |>.comp_hasDerivAt t ((hc.differentiable (by simp)) t).hasDerivAt
  rw [h, map_zero] at hd
  have hd' : HasDerivAt (fun t : ℝ => ((9 / 4 : ℝ) : ℂ) * Complex.exp (t * Complex.I))
      (((9 / 4 : ℝ) : ℂ) * (Complex.exp (t * Complex.I) * Complex.I)) t := by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
    simpa using h1.const_mul ((9 / 4 : ℝ) : ℂ)
  have he : (planeCoord ∘ fun t : ℝ => tubeMap (t, 0)) =
      fun t : ℝ => ((9 / 4 : ℝ) : ℂ) * Complex.exp (t * Complex.I) := by
    funext t
    simp [tubeMap]
  rw [he] at hd
  have := hd.unique hd'
  simp [Complex.exp_ne_zero] at this

/-- The image of the circle in the ball, as a knot. -/
def coreKnot : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 where
  toFun _ t := φ (tubeMap (t, 0))
  contMDiff' _ :=
    (hφ.comp (contDiff_tubeMap.comp (contDiff_id.prodMk contDiff_const))).contMDiff
  periodic' _ t := by simp only [tubeMap_periodic]
  mfderiv_ne_zero' _ t := by
    intro h
    have hc : ContDiff ℝ ∞ fun t : ℝ => tubeMap (t, 0) :=
      contDiff_tubeMap.comp (contDiff_id.prodMk contDiff_const)
    have hd := ((hφ.differentiable (by simp)) (tubeMap (t, 0))).hasFDerivAt.comp_hasDerivAt t
      ((hc.differentiable (by simp)) t).hasDerivAt
    rw [mfderiv_eq_fderiv] at h
    have h1 : fderiv ℝ (φ ∘ fun t : ℝ => tubeMap (t, 0)) t 1 = 0 := by
      show fderiv ℝ (fun t : ℝ => φ (tubeMap (t, 0))) t 1 = 0
      rw [h]
      rfl
    rw [hd.hasFDerivAt.fderiv] at h1
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
    have hA := ((fderiv ℝ φ (tubeMap (t, 0))).toContinuousLinearEquivOfDetNeZero
      (hdet _).ne').injective
    exact deriv_tubeMap_zero_ne_zero t (hA (by
      rw [map_zero]
      exact h1))
  injective' _ _ s t h := by
    refine ⟨Subsingleton.elim _ _, (tubeMap_injective (w := 0) (w' := 0) (by simp) (by simp)
      (hinj ?_ ?_ h)).2⟩ <;>
    exact supportSet_subset_standardBall (coreSet_subset_supportSet (tubeMap_zero_mem _))

/-- The core knot is the image of the centre line. -/
theorem coreKnot_apply (i : Fin 1) (t : ℝ) :
    coreKnot hφ hinj hdet i t = φ (tubeMap (t, 0)) := rfl

/-- The core knot runs through the image of the core. -/
theorem range_coreKnot : range (coreKnot hφ hinj hdet 0) = φ '' coreSet := by
  rw [coreSet_eq_range, ← range_comp]
  rfl

include hφ hinj hdet in
/-- The complement of the image of the circle is path connected. -/
theorem isPathConnected_compl_image_coreSet : IsPathConnected (φ '' coreSet)ᶜ := by
  obtain ⟨T⟩ := Tube.nonempty (coreKnot hφ hinj hdet)
  rw [← range_coreKnot hφ hinj hdet]
  exact T.isPathConnected_compl_range 0

include hφ hinj hdet in
/-- The inverse twist in the ball is smooth off the image of the circle. -/
theorem contDiffAt_ballUntwist {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ φ '' coreSet) :
    ContDiffAt ℝ ∞ (ballUntwist φ) p :=
  contDiffAt_inBall hφ hinj hdet (fun _ => untwistMap_eq_self) (fun _ => contDiffAt_untwistMap) hp

include hφ hinj hdet in
/-- **The twist in the ball preserves the orientation.** -/
theorem det_fderiv_ballTwist_pos {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ φ '' coreSet) :
    0 < (fderiv ℝ (ballTwist φ) p).det := by
  set U := (φ '' coreSet)ᶜ with hU
  have hUo : IsOpen U := by
    rw [hU, ← range_coreKnot hφ hinj hdet]
    exact ((coreKnot hφ hinj hdet).isCompact_range_component 0).isClosed.isOpen_compl
  have hne : ∀ x ∈ U, (fderiv ℝ (ballTwist φ) x).det ≠ 0 := by
    intro x hx h0
    have h1 := ((contDiffAt_ballUntwist hφ hinj hdet (ballTwist_notMem hinj hx)).differentiableAt
      (by simp)).hasFDerivAt.comp x
      ((contDiffAt_ballTwist hφ hinj hdet hx).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (ballUntwist φ ∘ ballTwist φ)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x := by
      refine (hasFDerivAt_id x).congr_of_eventuallyEq ?_
      filter_upwards [hUo.mem_nhds hx] with y hy
      exact ballUntwist_ballTwist hinj hy
    have h3 : ((fderiv ℝ (ballUntwist φ) (ballTwist φ x)).comp
        (fderiv ℝ (ballTwist φ) x)).det = 1 := by
      rw [h1.unique h2]
      exact LinearMap.det_id
    have h4 : LinearMap.det
        ((fderiv ℝ (ballTwist φ) x : _ →L[ℝ] _) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 0 := h0
    have h5 : LinearMap.det (((fderiv ℝ (ballUntwist φ) (ballTwist φ x)).comp
        (fderiv ℝ (ballTwist φ) x) : _ →L[ℝ] _) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1 := h3
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h4, mul_zero] at h5
    exact zero_ne_one h5
  have hc : ContinuousOn (fun x => (fderiv ℝ (ballTwist φ) x).det) U := fun x hx =>
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((contDiffAt_ballTwist hφ hinj hdet hx).fderiv_right (m := 0) (by simp)).continuousAt
        ).continuousWithinAt
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ φ '' supportSet :=
    (ne_univ_iff_exists_notMem _).1 (isCompact_supportSet.image hφ.continuous).ne_univ
  have hx₀U : x₀ ∈ U := fun h => hx₀ (image_mono coreSet_subset_supportSet h)
  have hone : (fderiv ℝ (ballTwist φ) x₀).det = 1 := by
    have : ballTwist φ =ᶠ[𝓝 x₀] id := by
      filter_upwards [((isCompact_supportSet.image hφ.continuous).isClosed.isOpen_compl).mem_nhds
        hx₀] with y hy
      exact ballTwist_eq_self hinj hy
    rw [this.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  by_contra hle
  obtain ⟨z, hz, hz0⟩ :=
    (isPathConnected_compl_image_coreSet hφ hinj hdet).isConnected.isPreconnected.intermediate_value
    hp hx₀U hc ⟨not_lt.1 hle, hone.ge.trans' zero_le_one⟩
  exact hne z hz hz0

end Knot.CrossingTwist
