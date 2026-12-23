/-
The map that puts products in the shell of the 4-ball is an immersion.
-/
import Canon.Lemmas.Lasagna.UnitBall.RadialProduct

/-!
# The slab in the shell of the 4-ball

The map `(x, t) ↦ (1 + t)/2 • x`, with `x` seen in the sphere, takes the slab `0 ≤ t ≤ 1` to the
shell `1/2 ≤ ‖v‖ ≤ 1`.  Above the time `-1` it is an injective immersion.

## Main results

* `Lasagna.RadialProduct.contDiff_radial`, `Lasagna.RadialProduct.injOn_radial` and
  `Lasagna.RadialProduct.injective_fderiv_radial`: an injective immersion.
* `Lasagna.RadialProduct.eq_of_radial_eq_smul`: the points of a ray.
-/

open scoped ContDiff
open Metric Set Function Knot

noncomputable section

namespace Lasagna.RadialProduct

/-- The radius of a point of the shell. -/
theorem norm_radial {q : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : -1 ≤ q.2) :
    ‖((1 + q.2) / 2) • (stereoInv q.1 : EuclideanSpace ℝ (Fin 4))‖ = (1 + q.2) / 2 := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]

/-- The map into the shell is smooth. -/
theorem contDiff_radial : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
    ((1 + q.2) / 2) • (stereoInv q.1 : EuclideanSpace ℝ (Fin 4)) :=
  ((contDiff_const.add contDiff_snd).div_const 2).smul (contDiff_coe_stereoInv.comp contDiff_fst)

/-- The points that the map takes to a ray. -/
theorem eq_of_radial_eq_smul {q : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : -1 < q.2)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {t : ℝ} (ht : 0 < t)
    (h : ((1 + q.2) / 2) • (stereoInv q.1 : EuclideanSpace ℝ (Fin 4)) =
      t • (p : EuclideanSpace ℝ (Fin 4))) :
    q.2 = 2 * t - 1 ∧ stereoInv q.1 = p := by
  have hn := congrArg norm h
  rw [norm_radial hq.le, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg ht.le] at hn
  refine ⟨by linarith, Subtype.ext (smul_right_injective _ ht.ne' ?_)⟩
  rwa [hn] at h

/-- The map into the shell is injective above the time `-1`. -/
theorem injOn_radial : InjOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
    ((1 + q.2) / 2) • (stereoInv q.1 : EuclideanSpace ℝ (Fin 4))) {q | -1 < q.2} := by
  intro p hp q hq h
  have hq' : -1 < q.2 := hq
  obtain ⟨h1, h2⟩ := eq_of_radial_eq_smul hp (by linarith) h
  exact Prod.ext (stereoInv_injective h2) (by linarith)

/-- The map into the shell is an immersion above the time `-1`. -/
theorem injective_fderiv_radial {q : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : -1 < q.2) :
    Injective (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
      ((1 + q.2) / 2) • (stereoInv q.1 : EuclideanSpace ℝ (Fin 4))) q) := by
  obtain ⟨x, t⟩ := q
  have ht : (1 + t) / 2 ≠ 0 := by
    have : -1 < t := hq
    linarith
  refine (injective_iff_map_eq_zero _).2 fun ⟨u, s⟩ h => ?_
  rw [fderiv_radial] at h
  have ho : inner ℝ (stereoInv x : EuclideanSpace ℝ (Fin 4))
      (fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x u) = 0 := by
    have hd := (contDiff_coe_stereoInv.differentiable (by simp) x).hasFDerivAt
    have e : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ)) _ x :=
      (hd.inner ℝ hd).congr_of_eventuallyEq (.of_forall fun y => by simp)
    have e' := DFunLike.congr_fun (e.unique (hasFDerivAt_const (1 : ℝ) x)) u
    simpa [fderivInnerCLM_apply, real_inner_comm] using e'
  have hs := congrArg (inner ℝ (stereoInv x : EuclideanSpace ℝ (Fin 4))) h
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ho, inner_zero_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at hs
  have hs0 : s = 0 := by linarith
  rw [hs0, zero_div, zero_smul, zero_add, smul_eq_zero, or_iff_right ht] at h
  exact Prod.ext (fderiv_coe_stereoInv_injective x (h.trans (map_zero _).symm)) hs0

end Lasagna.RadialProduct

end
