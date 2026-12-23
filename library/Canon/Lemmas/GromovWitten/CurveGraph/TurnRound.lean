/-
Spheres that are turned round.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Assembly

/-!
# Spheres that are turned round

The map `z ↦ z⁻¹` of the sphere exchanges its ends `0` and `∞`.

## Main definitions

* `GromovWitten.CurveGraph.turnRound`: the sphere, turned round or not.

## Main results

* `GromovWitten.CurveGraph.turnRound_endPoint`: what happens to the ends.
* `GromovWitten.CurveGraph.map_pow_turnRound`: it commutes with the powers.
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps (endPoint)

/-- The map `z ↦ z⁻¹` of the sphere if `b` is true, and the identity if it is false. -/
def turnRound (b : Bool) (z : OnePoint ℂ) : OnePoint ℂ :=
  if b then sphereInv z else z

@[simp]
theorem turnRound_false (z : OnePoint ℂ) : turnRound false z = z :=
  rfl

@[simp]
theorem turnRound_true (z : OnePoint ℂ) : turnRound true z = sphereInv z :=
  rfl

@[simp]
theorem turnRound_turnRound (b : Bool) (z : OnePoint ℂ) : turnRound b (turnRound b z) = z := by
  cases b
  · rfl
  · exact sphereInv_sphereInv z

@[simp]
theorem turnRound_endPoint (b s : Bool) : turnRound b (endPoint s) = endPoint (s ^^ b) := by
  cases b <;> cases s <;> simp [endPoint]

theorem bijective_turnRound (b : Bool) : Bijective (turnRound b) :=
  ⟨LeftInverse.injective (turnRound_turnRound b), RightInverse.surjective (turnRound_turnRound b)⟩

theorem isOpenEmbedding_turnRound (b : Bool) : IsOpenEmbedding (turnRound b) := by
  cases b
  · exact .id
  · exact sphereInvHomeomorph.isOpenEmbedding

theorem mdifferentiable_turnRound (b : Bool) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (turnRound b) := by
  cases b
  · exact mdifferentiable_id
  · exact ComplementaryLemmas.Plumbing.mdifferentiable_of_finite sphereInvHomeomorph.continuous
      (finite_singleton 0) fun z hz => ⟨differentiableAt_inv hz, sphereInv_coe_of_ne hz⟩

/-- A cover `z ↦ z ^ d` that is turned round is the same cover. -/
theorem map_pow_turnRound (b : Bool) {d : ℕ} (hd : d ≠ 0) (z : OnePoint ℂ) :
    OnePoint.map (· ^ d) (turnRound b z) = turnRound b (OnePoint.map (· ^ d) z) := by
  cases b
  · rfl
  induction z using OnePoint.rec with
  | infty => simp [hd]
  | coe z =>
    by_cases hz : z = 0
    · simp [hz, hd]
    · simp [sphereInv_coe_of_ne, hz]

end GromovWitten.CurveGraph
