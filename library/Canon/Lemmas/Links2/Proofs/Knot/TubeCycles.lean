import Canon.Lemmas.Links2.Proofs.SingularHomology.ChainsOver
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantModB
import Canon.Bridge.Proofs.Surgery.Tube
import Canon.Published2.TubeCycles

/-!
# Meridian and longitude cycles of open tubes

The proofs about surgery use the meridian and the longitude of radius `r` of a family of open tubes
around a link of `ℝ³`, as chains of Mathlib's singular complex.  They are the official meridian and
longitude cycles of the tubular neighbourhood with the same tubes.

## Main results

* `Published2.Links.TubeCycles.tubeMeridianChain_eq`: the meridians.
* `Published2.Links.TubeCycles.tubeLongitudeChain_eq`: the longitudes.
-/

noncomputable section

open Canon.FieldDegree Published2.Links.SingularHomology Real

namespace Published2.Links.TubeCycles

variable {n : ℕ} {L : Canon.Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  (h : L.IsOpenTubeFamily τ) (e : Fin n ≃ Fin L.numComponents) (i : Fin n) (r : ℝ)

/-- For every family of open tubes around a link of `ℝ³`, every component and every radius the
meridian that the proofs use is the official meridian cycle over the starting point. -/
theorem tubeMeridianChain_eq : intEquiv _ 1 (tubeMeridianChain h (e i) r) =
    Published2.TubeCycles.meridian (Knot.Tube.ofPeriodOne h e) i 0 r := by
  refine (intEquiv_toChain _).trans (congrArg (overSimplex ℤ) (ContinuousMap.ext fun x => ?_))
  change τ (e i) (0, r * Canon.unitPoint (x 1)) =
    τ (e i) ((2 * π)⁻¹ * 0, r * Complex.exp (2 * π * (x 1 : ℝ) * Complex.I))
  rw [mul_zero, Canon.unitPoint, Circle.coe_exp]
  push_cast
  rfl

/-- For every family of open tubes around a link of `ℝ³`, every component and every radius the
longitude that the proofs use is the official longitude cycle. -/
theorem tubeLongitudeChain_eq : intEquiv _ 1 (tubeLongitudeChain h (e i) r) =
    Published2.TubeCycles.longitude (Knot.Tube.ofPeriodOne h e) i r := by
  refine (intEquiv_toChain _).trans (congrArg (overSimplex ℤ) (ContinuousMap.ext fun x => ?_))
  change τ (e i) (x 1, r) = τ (e i) ((2 * π)⁻¹ * (2 * π * x 1), r)
  rw [inv_mul_cancel_left₀ (by positivity)]

end Published2.Links.TubeCycles
