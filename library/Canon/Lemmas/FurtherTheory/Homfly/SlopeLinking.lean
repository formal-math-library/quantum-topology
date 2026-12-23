/-
The self-linking of the curves of the standard torus in space.
-/
import Canon.Lemmas.Homfly.FramedSkein.StackedSlopes

/-!
# The self-linking of the curves of the standard torus

## Main results

* `Skein.totalLinkingIntegral_slopeBand`: the band over the curve of slope `(p, q)`, framed by the
  torus, has self-linking number `p q` in space.
-/

namespace Skein

open Real GaussLinking TorusChart
open Knot (coords3_apply)

/-- The band over the curve of slope `(p, q)` has self-linking number `p q` in space. -/
theorem totalLinkingIntegral_slopeBand (p q : ℤ) :
    totalLinkingIntegral (fun i x => thickTorusEmbedding (slopeBand p q i x)) =
      4 * π * ((p * q : ℤ) : ℝ) := by
  have e : ∀ t : ℝ, edgeCurve (fun i x => thickTorusEmbedding (slopeBand p q i x)) 0 t =
      fun u => torusPoint (radius t) (p * (2 * π * u)) (q * (2 * π * u)) := fun t => by
    funext u
    have h1 : 2 * π * p * u = p * (2 * π * u) := by ring
    have h2 : 2 * π * q * u = q * (2 * π * u) := by ring
    simp only [edgeCurve, slopeBand, Torus.slopeParam, thickTorusEmbedding_exp, coords3_apply,
      torusPoint, h1, h2]
    rfl
  rw [totalLinkingIntegral, Fin.sum_univ_one, Fin.sum_univ_one, e, e,
    (gaussLinking_unit_slope p q p q (by norm_num : (-1 : ℝ) < 1)).1, Int.cast_mul, mul_assoc]

end Skein
