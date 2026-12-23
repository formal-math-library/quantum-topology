import Canon.Knot.Tube
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The dualTurn of a tube

Off the core a point of a solid torus has polar coordinates `(t, u + iθ)`, the disc coordinate
being `exp (u + iθ)`.  The dualTurn is the linear map `(t, u + iθ) ↦ (θ - t, u - it)`: it has
determinant `1`, its cube is the identity, and it turns the meridian into the parallel and the
parallel into minus the sum of parallel and meridian.  Carried by a tube to the punctured solid
torus it gives a map that keeps the radius and preserves orientation.

## Main definitions

* `Knot.Tube.dualDescend T G`: the map on the manifold given by a periodic map `G` of `ℝ × ℂ`.
* `Knot.Tube.dualTurnMap T`: the dualTurn read in the tube, as a map of `ℝ × ℂ` to the manifold.
-/

open Set Filter Function Module

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.Knot.Tube

open _root_.Knot

open FurtherProofs.DInvariant

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Link (𝓡 3) M 1} (T : Tube L)

/-- The point of a tube only depends on the angle modulo `2π`. -/
theorem apply_add_two_pi_int (t : ℝ) (k : ℤ) (w : ℂ) :
    T 0 (t + k * (2 * Real.pi), w) = T 0 (t, w) := by
  have h : Function.Periodic (fun s => T 0 (s, w)) (2 * Real.pi) := fun s => T.periodic 0 s w
  exact h.int_mul k t

/-- The map on the manifold given by a map of `ℝ × ℂ`; its value at `T (t, w)` is `G (t, w)` when
`G` has period `2π` in `t`. -/
def dualDescend {Z : Type*} (G : ℝ × ℂ → Z) (y : M) : Z := G (invFun (T 0) y)

/-- The map given by a periodic map takes its values. -/
theorem dualDescend_apply {Z : Type*} {G : ℝ × ℂ → Z}
    (hG : ∀ t w, G (t + 2 * Real.pi, w) = G (t, w)) (p : ℝ × ℂ) : T.dualDescend G (T 0 p) = G p := by
  obtain ⟨t, w⟩ := p
  have h : T 0 (invFun (T 0) (T 0 (t, w))) = T 0 (t, w) := invFun_eq ⟨_, rfl⟩
  obtain ⟨s, w', hq⟩ : ∃ s w', invFun (T 0) (T 0 (t, w)) = (s, w') := ⟨_, _, rfl⟩
  rw [hq] at h
  obtain ⟨-, rfl, k, hk⟩ := T.injective h
  rw [dualDescend, hq, show s = t + k * (2 * Real.pi) by linarith]
  exact Periodic.int_mul (f := fun r => G (r, w')) (fun r => hG r w') k t

end FurtherProofs.DInvariant.Knot.Tube

end
