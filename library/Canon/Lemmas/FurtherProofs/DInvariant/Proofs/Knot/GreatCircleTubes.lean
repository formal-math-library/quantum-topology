import Canon.Knot.Framing
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.GreatCircleGroup
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.SphereTubeWinding

/-!
# Tubes of the great circle

For an arbitrary tube `T` of the great circle `Knot.SphereTube.greatCircle` this file relates the
framing and the orientation of `T` to the integers of its parallel and of its meridian in the
group of the great circle.

* `FurtherProofs.DInvariant.Knot.SphereTube.tube_isZeroFramed_iff`: the `k` times twisted tube is
  zero-framed exactly for `k = 0`. -/

open scoped Manifold ContDiff

open unitInterval Metric

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

namespace SphereTube

open _root_.Knot.SphereTube

/-- A tube of the great circle is zero-framed exactly when its parallel has integer `0` in the
group of the great circle. -/
theorem isZeroFramed_iff (T : Tube greatCircle) :
    T.IsZeroFramed ↔ Sphere3.groupEquivOfEq (range_greatCircle 0) (T.framingBase 0)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop 0))) = 1 := by
  unfold Tube.IsZeroFramed Tube.parallelHomology
  rw [Fin.forall_fin_one, ← MonoidHom.mem_ker, Abelianization.ker_of,
    Sphere3.commutator_eq_bot (range_greatCircle 0), Subgroup.mem_bot, MulEquiv.map_eq_one_iff]

/-- The integer of the parallel of the `k` times twisted tube, in the complement of the
component, is `k`. -/
theorem groupEquivOfEq_parallelLoop_tube (k : ℤ) :
    Sphere3.groupEquivOfEq (range_greatCircle 0) ((tube k).framingBase 0)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((tube k).parallelLoop 0))) =
      Multiplicative.ofAdd k := by
  refine (Sphere3.groupEquivOfEq_eq_iff (range_greatCircle 0) _
    ⟨fun s => k * (2 * Real.pi * s), by fun_prop⟩
    (fun _ => (Real.sqrt 2)⁻¹) (fun _ => by positivity) (fun s => ?_) (fun s => ?_) k).2 ?_
  · show tubeFun k (2 * Real.pi * s, 1) 2 = _
    have h := tubeFun_exp_apply_two k (2 * Real.pi * s) 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, add_zero] at h
    rw [h]
    rfl
  · show tubeFun k (2 * Real.pi * s, 1) 3 = _
    have h := tubeFun_exp_apply_three k (2 * Real.pi * s) 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, add_zero] at h
    rw [h]
    rfl
  · show (k : ℝ) * (2 * Real.pi * ((1 : I) : ℝ)) = k * (2 * Real.pi * ((0 : I) : ℝ)) +
      k * (2 * Real.pi)
    simp

/-- The `k` times twisted tube of the great circle is zero-framed exactly for `k = 0`. -/
theorem tube_isZeroFramed_iff (k : ℤ) : (tube k).IsZeroFramed ↔ k = 0 := by
  rw [isZeroFramed_iff, groupEquivOfEq_parallelLoop_tube]
  exact ⟨fun h => by simpa using congrArg Multiplicative.toAdd h, fun h => by rw [h]; rfl⟩

end SphereTube

end FurtherProofs.DInvariant.Knot
