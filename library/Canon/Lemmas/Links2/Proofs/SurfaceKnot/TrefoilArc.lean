import Canon.Lemmas.SurfaceKnot.TwistSpun.Curve
import Canon.Published2.PolynomialTrefoil

/-!
# The long trefoil inside the ball

The proof spins an arc in the unit ball. It is the official polynomial trefoil, scaled down with its
second and third coordinate exchanged, and bent to the axis outside the knotted part.

## Main results

* `Published2.Links.TwistSpun.trefoilArc_eq_lineMap`: the whole arc.
* `Published2.Links.TwistSpun.trefoilArc_eq`: its knotted part.
-/

noncomputable section

namespace Published2.Links.TwistSpun

open _root_.SurfaceKnot.TwistSpun

/-- Space scaled down with the second and third coordinate exchanged. -/
def scaleDown (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0 / 64, x 2 / 1024, x 1 / 1024]

/-- **The long trefoil.** The arc of the proof is the official curve moved on straight lines towards
the axis, by the function `bend`, and scaled down. -/
theorem trefoilArc_eq_lineMap (t : ℝ) : trefoilArc (9 * t / 64) = scaleDown
    (AffineMap.lineMap (EuclideanSpace.single 0 (9 * t)) (polynomialTrefoil t) (bend t)) := by
  have h : 64 * (9 * t / 64) / 9 = t := by ring
  ext i
  fin_cases i <;>
    simp [trefoilArc, scaleDown, h, trefoilX, trefoilY, trefoilZ, polynomialTrefoil,
      AffineMap.lineMap_apply]
  ring

/-- The knotted part of the arc is the official curve, scaled down. -/
theorem trefoilArc_eq {t : ℝ} (ht : |t| ≤ 9 / 4) :
    trefoilArc (9 * t / 64) = scaleDown (polynomialTrefoil t) := by
  rw [trefoilArc_eq_lineMap, bend_eq_one ht, AffineMap.lineMap_apply_one]

end Published2.Links.TwistSpun
