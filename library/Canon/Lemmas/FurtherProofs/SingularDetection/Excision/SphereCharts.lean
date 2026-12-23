/-
Coordinates of the 3-sphere about the two circles of the Hopf link.
-/
import Canon.Lemmas.Kirby.FullTwist
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Lasagna.SphereSquare.UnitPoint
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.TubeCharts

/-!
# Coordinates of the 3-sphere about two great circles

The points of the 3-sphere off one of the two great circles of the Hopf link are given by an angle
and a complex number, the quotient of the other coordinate.

## Main results

* `SingularDetection.isSolidChart_unitPoint`, `SingularDetection.isSolidChart_unitPoint'`: these
  coordinates preserve orientation.
-/

open Lasagna.SphereSquare
open scoped Manifold ContDiff
open Metric (sphere)

noncomputable section

namespace FurtherProofs.SingularDetection

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The coordinates about the first circle are those of its standard tube. -/
theorem unitPoint_exp (q : ℝ × ℂ) :
    unitPoint (Circle.exp q.1, q.2) = Knot.SphereTube.tubeMap 0 q := by
  rw [Circle.coe_exp]
  have h0 : (Complex.exp (q.1 * Complex.I), q.2) ≠ 0 := fun h =>
    Complex.exp_ne_zero _ (congrArg Prod.fst h)
  have h1 : complexCoords.symm (Complex.exp (q.1 * Complex.I), q.2) =
      !₂[Real.cos q.1, Real.sin q.1, q.2.re, q.2.im] := by
    show !₂[_, _, _, _] = _
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h2 : ‖(!₂[Real.cos q.1, Real.sin q.1, q.2.re, q.2.im] : EuclideanSpace ℝ (Fin 4))‖ =
      Knot.SphereTube.rho q := by
    rw [EuclideanSpace.norm_eq, Knot.SphereTube.rho, Fin.sum_univ_four]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
    simp
    linarith [Real.cos_sq_add_sin_sq q.1]
  refine Subtype.ext ?_
  rw [coe_unitPoint_eq h0, h1, h2]
  show _ = Knot.SphereTube.tubeFun 0 q
  simp [Knot.SphereTube.tubeFun, Knot.SphereTube.twist]

/-- The exchange of the two circles. -/
theorem sphereEquiv_unitPoint {z : ℂ × ℂ} (hz : z ≠ 0) :
    Manifold.sphereEquiv Manifold.swapPairs (unitPoint z) = unitPoint z.swap := by
  have hz' : z.swap ≠ 0 := fun h => hz (Prod.swap_injective h)
  have h1 : complexCoords.symm z.swap = Manifold.swapPairs (complexCoords.symm z) := by
    rw [Manifold.swapPairs_apply]
    rfl
  refine Subtype.ext ?_
  show Manifold.swapPairs (unitPoint z : EuclideanSpace ℝ (Fin 4)) = _
  rw [coe_unitPoint_eq hz, coe_unitPoint_eq hz', h1, map_smul, LinearIsometryEquiv.norm_map]

/-- **The coordinates about the first circle** preserve orientation. -/
theorem isSolidChart_unitPoint :
    IsSolidChart (Manifold.sphereOrientation 3) (fun a w => unitPoint (a, w)) Set.univ :=
  fun s z _ => by
    have h : (fun q : ℝ × ℂ => unitPoint (Circle.exp q.1, q.2)) = Knot.SphereTube.tubeMap 0 :=
      funext unitPoint_exp
    exact h ▸ ⟨((Knot.SphereTube.tube 0).contMDiff_self 0).contMDiffAt,
      Knot.SphereTube.preservesOrientation_tube 0 0 _⟩

/-- The coordinates about the second circle preserve orientation. -/
theorem isSolidChart_unitPoint' :
    IsSolidChart (Manifold.sphereOrientation 3) (fun p z => unitPoint (z, p)) Set.univ := by
  have h : (fun (p : Circle) (z : ℂ) => unitPoint (z, p)) = fun (p : Circle) (z : ℂ) =>
      Manifold.sphereEquiv Manifold.swapPairs (unitPoint (p, z)) := funext₂ fun p z => by
    rw [sphereEquiv_unitPoint fun h => Circle.coe_ne_zero p (congrArg Prod.fst h)]
    rfl
  rw [h]
  exact isSolidChart_unitPoint.postcomp ((Manifold.contMDiff_sphereEquiv (n := 3) _).of_le le_top)
    ((Manifold.preserves_sphereEquiv_iff 3 Manifold.swapPairs).2
      (by rw [Kirby.det_swapPairs]; exact one_pos))

end FurtherProofs.SingularDetection
