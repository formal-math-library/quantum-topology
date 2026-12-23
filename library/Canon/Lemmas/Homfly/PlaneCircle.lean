/-
The flat unit circle as a framed link of three-space.
-/
import Canon.Homfly.SurfaceSkein
import Canon.Knot.Standard
import Canon.Lemmas.Knot.StandardCurves

/-!
# The flat unit circle

## Main definitions

* `Homfly.PlaneCircle.circle`: the unit circle of the plane with the vertical field.

## Main results

* `Homfly.PlaneCircle.points_circle`, `Homfly.PlaneCircle.isSurfaceTangle_circle`.
-/

noncomputable section

namespace Homfly.PlaneCircle

open Set Real
open scoped ContDiff

/-- The circle of radius `1` about the origin, run counterclockwise, with the vertical field. -/
def circle : FramedCurves :=
  ⟨0, 1, Fin.elim0, fun _ => (fun t => Knot.unknotCurve (2 * π * t), fun _ => vertical)⟩

/-- The velocity of the circle. -/
theorem hasDerivAt_unknotCurve (t : ℝ) :
    HasDerivAt (fun t => Knot.unknotCurve (2 * π * t))
      (!₂[-(2 * π * sin (2 * π * t)), 2 * π * cos (2 * π * t), 0] :
        EuclideanSpace ℝ (Fin 3)) t := by
  have hl : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 fun k => ?_)
  fin_cases k
  · exact hl.cos.congr_deriv (by simp; ring)
  · exact hl.sin.congr_deriv (by simp; ring)
  · exact hasDerivAt_const t 0

/-- The circle is a framed link in three-space. -/
theorem isSurfaceTangle_circle : IsSurfaceTangle univ ∅ ∅ circle := by
  refine ⟨fun i => i.elim0, fun j => ⟨?_, contDiff_const, ?_, fun _ => rfl, fun t => ⟨?_, ?_⟩⟩,
    fun i => i.elim0, fun j j' t ht t' ht' h => ⟨Subsingleton.elim (α := Fin 1) _ _, ?_⟩,
    fun i => i.elim0, fun i => i.elim0, fun j t => by simp [thickening], by simp [circle],
    by simp [circle], fun i => i.elim0⟩
  · exact Knot.contDiff_unknotCurve.comp (contDiff_const.mul contDiff_id)
  · intro t
    show Knot.unknotCurve _ = Knot.unknotCurve _
    rw [mul_add, mul_one]
    exact Knot.periodic_unknotCurve _
  · show deriv (fun t => Knot.unknotCurve (2 * π * t)) t ≠ 0
    rw [(hasDerivAt_unknotCurve t).deriv]
    intro h
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h
    simp [pi_ne_zero] at h0 h1
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [h0, h1] at this
    norm_num at this
  · intro a h
    replace h : vertical = a • deriv (fun t => Knot.unknotCurve (2 * π * t)) t := h
    rw [(hasDerivAt_unknotCurve t).deriv] at h
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h
    simp [vertical] at this
  · obtain ⟨m, hm⟩ := Knot.unknotCurve_injective h
    have hπ := two_pi_pos
    have h1 : t - t' = m := by nlinarith
    have hlt : |(m : ℝ)| < 1 := by
      rw [← h1, abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    subst this
    simpa [sub_eq_zero] using h1

/-- Its framed points are those of the unit circle with the vertical field. -/
theorem points_circle :
    circle.points = framedPointsOn (Knot.unknot 0) (fun _ => vertical) univ := by
  have h : circle.points =
      framedPointsOn (circle.2.2.2 (0 : Fin 1)).1 (circle.2.2.2 (0 : Fin 1)).2 univ := by
    ext q
    constructor
    · rintro (h | h) <;> obtain ⟨i, h⟩ := mem_iUnion.1 h
      · exact i.elim0
      · exact h
    · exact fun h => Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), h⟩)
  rw [h]
  have hu : ∀ t, (Knot.unknot 0) t = Knot.unknotCurve t := fun t => rfl
  have hp : (2 * π : ℝ) ≠ 0 := two_pi_pos.ne'
  have hd : ∀ t, deriv (fun t => Knot.unknotCurve (2 * π * t)) t =
      (2 * π) • deriv Knot.unknotCurve (2 * π * t) := fun t => by rw [deriv_comp_mul_left]
  ext q
  constructor
  · rintro ⟨t, -, a, e, b, ha, he, rfl⟩
    refine ⟨2 * π * t, mem_univ _, a * (2 * π), e, b * (2 * π), by positivity, he, ?_⟩
    simp [circle, hd, funext hu, smul_smul]
  · rintro ⟨t, -, a, e, b, ha, he, rfl⟩
    refine ⟨t / (2 * π), mem_univ _, a / (2 * π), e, b / (2 * π), by positivity, he, ?_⟩
    have h1 : 2 * π * (t / (2 * π)) = t := by field_simp
    simp [circle, hd, funext hu, smul_smul, h1, div_mul_cancel₀ _ hp]

/-- The circle lies in the standard cube. -/
theorem mem_standardBall_of_mem_points {q} (hq : q ∈ circle.points) :
    q.1 ∈ Skein.standardBall := by
  rw [points_circle] at hq
  obtain ⟨t, -, a, e, b, -, -, rfl⟩ := hq
  intro k
  show |Knot.unknotCurve t k| ≤ 3
  fin_cases k <;> simp [Knot.unknotCurve] <;>
    linarith [abs_cos_le_one t, abs_sin_le_one t]

end Homfly.PlaneCircle
