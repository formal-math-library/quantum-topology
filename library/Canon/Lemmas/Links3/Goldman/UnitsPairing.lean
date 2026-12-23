import Canon.Goldman.CupPairing
import Canon.Lemmas.Goldman.LieGroup.UnitsCurve
import Mathlib.Analysis.Matrix.Normed

/-!
# The cup product pairing for representations by units of an algebra

For representations by the units of a normed algebra, such as the invertible matrices, the adjoint
action is conjugation.

## Main results

* `Published3.cupPairing_units`: the cup product pairing.
-/

open scoped Manifold ContDiff Topology

namespace Published3

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {R : Type*} [NormedRing R] [CompleteSpace R]
  [NormedAlgebra 𝕜 R] {π : Type*} [Group π]

set_option backward.isDefEq.respectTransparency false in
/-- The cup product pairing for a representation by units. -/
theorem cupPairing_units (B : LinearMap.BilinForm 𝕜 R) (φ : π →* Rˣ) (c : π × π →₀ ℤ)
    (u v : π → R) : Goldman.cupPairing 𝓘(𝕜, R) B φ c u v =
      c.sum fun ab m => m • B (u ab.1) (φ ab.1 * v ab.2 * (φ ab.1)⁻¹.1) :=
  Finset.sum_congr rfl fun ab _ =>
    congrArg (fun X => c ab • B (u ab.1) X) (Units.mfderiv_conj_apply (φ ab.1) (v ab.2))

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- The trace form `(X, Y) ↦ tr (X Y)` on complex matrices. -/
def traceForm : LinearMap.BilinForm ℂ (Matrix n n ℂ) :=
  (LinearMap.mul ℂ (Matrix n n ℂ)).compr₂ (traceLinearMap n ℂ ℂ)

end Published3
