/-
A one-form and a weight for which the short orbits of a flow have the least integrals.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.CollarForm
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.ShortSystem

/-!
# Areas and least integrals over the short orbits

On a flow with boxes a one-form `l` and a weight `g` give an area form on the surface between the
graphs, with the integral of `dg ∧ dl` along an orbit as its density.  It is asked that this form is
non-negative off the regions under the middle discs, positive on orbits that join all the boxes, and
that the short orbits in one direction have the least integrals of `l`.

## Main definitions

* `RimField.FlowBoxes.IsJoinedIn`: orbits through a set join all the boxes;
* `RimField.FlowBoxes.HasShortActions`: the areas and the integrals of a flow with boxes.
-/

noncomputable section

open Filter Topology
open Canon (ClosedOrientedManifold LinearZeroFlow)
open GaugeAnalysis.ContactExistence (IsNonnegAt IsPositiveAt)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField.FlowBoxes

variable {M : ClosedOrientedManifold 3} {N : ℕ} {B : FlowBoxes M.carrier N}

variable (B) in
/-- The orbits through points of `P` from a source to a sink join all the boxes. -/
def IsJoinedIn (H : LinearZeroFlow M) (P : Set M.carrier) : Prop :=
  ∀ i j, Relation.EqvGen (fun i j => ∃ x ∈ P,
    Tendsto (fun t => H.flow t x) atBot (𝓝 (B.point i (0, 1))) ∧
      Tendsto (fun t => H.flow t x) atTop (𝓝 (B.point j (0, -1)))) i j

/-- The areas of a one-form `l` and a weight `g` on a flow with boxes are non-negative for the
orientation `o` off the orbits through the middle discs, and positive on orbits that join all the
boxes.  The form is closed near the orbits between saddles.  Among the systems of such orbits the
short ones, anticlockwise (`false`) or clockwise (`true`), have the least integral of `l`, with a
gap. -/
structure HasShortActions (o : Manifold.Orientation (𝓡 3) M.carrier) (h : B.Settles)
    (h' : B.reverse.Settles) (b : Bool)
    (l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (g : M.carrier → ℝ) : Prop where
  isWeight : IsWeight (toLinearZeroFlow h h') l g
  extDeriv_eq_zero : ∀ p ∈ (toLinearZeroFlow h h').zeros 1, ∀ q ∈ (toLinearZeroFlow h h').zeros 2,
    ∀ x, Tendsto (fun t => (toLinearZeroFlow h h').flow t x) atBot (𝓝 p) →
      Tendsto (fun t => (toLinearZeroFlow h h').flow t x) atTop (𝓝 q) →
        ∀ᶠ y in 𝓝 x, Manifold.extDeriv (𝓡 3) l y = 0
  isNonnegAt : ∀ x, (∀ t i w, ‖w‖ < 1 → (toLinearZeroFlow h h').flow t x ≠ B.point i (w, 0)) →
    IsNonnegAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
      (Manifold.differential (𝓡 3) g) (Manifold.extDeriv (𝓡 3) l)) x
  isJoinedIn : B.IsJoinedIn (toLinearZeroFlow h h') {x | IsPositiveAt o
    (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (Manifold.differential (𝓡 3) g)
      (Manifold.extDeriv (𝓡 3) l)) x}
  exists_gap : ∀ σ u, IsOrbitSystem (toLinearZeroFlow h h') σ u → (∀ w : RimSaddle B.turning,
    u (B.point w.1 (w.2, 0)) = B.point w.1 (shortOrbit (B.isTurning w.1) b w.2 0, 0)) →
      ∃ δ > 0, ∀ τ y, IsOrbitSystem (toLinearZeroFlow h h') τ y →
        (∀ q ∈ (toLinearZeroFlow h h').zeros 1, ∃ t, (toLinearZeroFlow h h').flow t (y q) = u q) ∨
          (∑ q ∈ (toLinearZeroFlow h h').zeros 1, orbitIntegral (toLinearZeroFlow h h') l (u q)) +
            δ ≤ ∑ q ∈ (toLinearZeroFlow h h').zeros 1, orbitIntegral (toLinearZeroFlow h h') l (y q)

end FurtherProofs.TautFoliation.RimField.FlowBoxes

end
