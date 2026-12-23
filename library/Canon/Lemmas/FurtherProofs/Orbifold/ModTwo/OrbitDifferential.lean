/-
The differential modulo two on the orbits of a group of symmetries.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Orbits

/-!
# The differential modulo two on orbits

A group of symmetries acts on the generators of instanton homology modulo two.  From one generator
there are as many trajectories to all generators in an orbit as from any other in the same orbit.

## Main definitions

* `FurtherProofs.Orbifold.ModTwoSlice.orbitDifferential N G`: the number of trajectories between
  two orbits.
* `FurtherProofs.Orbifold.ModTwoSlice.orbitBoundary G ε`: the boundary of a function of the orbits
  at all ends of an orbifold.
-/

open scoped Manifold Quaternion
open Function

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

open Classical in
/-- The number of trajectories modulo two from one generator in the orbit `s` to the generators in
the orbit `t`. -/
def orbitDifferential (N : ModTwoSlice) (G : Subgroup (N.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))
    (s t : N.datum.Orbit G) : ZMod 2 :=
  ∑ᶠ y : N.Generator, if SliceDatum.orbit G y = t then N.differential s.out y else 0

open Classical in
/-- The boundary of a function of the orbits at all ends.  The ends with positive signs are
outgoing. -/
def orbitBoundary {κ : Type*} [Fintype κ] {N : κ → ModTwoSlice}
    (G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) (ε : κ → ℝ)
    (f : (∀ k, (N k).datum.Orbit (G k)) → ZMod 2) (s : ∀ k, (N k).datum.Orbit (G k)) : ZMod 2 :=
  ∑ k, ∑ᶠ t, (if 0 < ε k then (N k).orbitDifferential (G k) t (s k) else
    (N k).orbitDifferential (G k) (s k) t) * f (update s k t)

end FurtherProofs.Orbifold.ModTwoSlice
