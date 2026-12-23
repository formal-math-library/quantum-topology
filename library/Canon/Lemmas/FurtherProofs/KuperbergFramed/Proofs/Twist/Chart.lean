/-
Charts around the discs along which a framing is twisted.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleChange
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Spiral.Frame

/-!
# Twist charts

A circle on a Heegaard surface bounds a disc on the side `h ≤ 0`. Next to this disc there is a
parallel one, along which a framing can be twisted. Both lie in one chart, in which the surface is a
cylinder.

## Main definitions

* `FurtherProofs.KuperbergFramed.IsTwistChart`: the chart.
-/

open Set Filter Topology Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Real

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {c : Circle → M}
  {E : VecThree → M}

/-- The map `E` from three-space to `M` is a chart around a disc which the circle `c` bounds on the
side `h ≤ 0` of the surface `h = 0`: this side is the inside of the cylinder of radius one around
the third axis, and the circle runs around the cylinder at the height `-2`. -/
structure IsTwistChart (o : Manifold.Orientation (𝓡 3) M) (h : M → ℝ) (c : Circle → M)
    (E : VecThree → M) : Prop where
  contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ E
  injective : Function.Injective E
  preserves : (Manifold.Orientation.euclidean 3).Preserves o E
  sign : ∀ x, SignType.sign (h (E x)) = SignType.sign (‖planeCoord x‖ - 1)
  base : E !₂[1, 0, -2] = c 1
  rim : ∃ φ, IsAngleChange φ ∧
    ∀ τ ∈ Ioo 0 (2 * π), E !₂[Real.cos τ, Real.sin τ, -2] = c (Circle.exp (φ τ))

namespace IsTwistChart

/-- A twist chart is an open embedding. -/
theorem isOpenEmbedding (hE : IsTwistChart o h c E) : IsOpenEmbedding E :=
  isOpenEmbedding_of_preserves hE.contMDiff hE.injective hE.preserves

/-- The surface is the cylinder. -/
theorem apply_eq_zero_iff (hE : IsTwistChart o h c E) (x : VecThree) :
    h (E x) = 0 ↔ ‖planeCoord x‖ = 1 := by
  rw [← sign_eq_zero_iff, hE.sign, sign_eq_zero_iff, sub_eq_zero]

end IsTwistChart

end FurtherProofs.KuperbergFramed
