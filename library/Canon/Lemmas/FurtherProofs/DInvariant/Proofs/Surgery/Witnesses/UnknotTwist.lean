import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surgery.UnknotFilling
import Canon.Manifold3.DehnSurgery

/-!
# The surgeries `μ + q λ` on the unknot

The exterior of the standard tube of the great circle `x₂ = x₃ = 0` of `S³` is the solid torus
`x₂² + x₃² ≥ 1/2`. In the complex coordinates `z = x₀ + i x₁`, `w = x₂ + i x₃` the map
`(z, w) ↦ (z (w/|w|)ᵠ, w)` is a homeomorphism of this solid torus, the `q`-fold twist. It fixes
the boundary torus as a set and carries the meridian `u ↦ (1, u)/√2` of the tube to the curve
`u ↦ (uᵠ, u)/√2` of slope `1/q`.
-/

open scoped Manifold

open Set Metric

noncomputable section

namespace FurtherProofs.DInvariant.Surgery.Unknot

/-- The surgery curve of slope `p/q` on the standard tube of the great circle is the curve
`u ↦ (uᵠ, uᵖ)/√2`. -/
lemma tubeCurve_tube_zero_eq (i : Fin 1) (p q : ℤ) (u : Circle) :
    Manifold3.tubeCurve (Knot.SphereTube.tube 0) i p q u =
      tubeFun (u ^ q) ((u ^ p : Circle) : ℂ) := by
  show Knot.SphereTube.tubeMap 0 ((q : ℝ) * Complex.arg (u : ℂ), ((u ^ p : Circle) : ℂ)) = _
  rw [tubeMap_zero_eq, Circle.exp_intCast_mul, Circle.exp_arg]

end FurtherProofs.DInvariant.Surgery.Unknot
