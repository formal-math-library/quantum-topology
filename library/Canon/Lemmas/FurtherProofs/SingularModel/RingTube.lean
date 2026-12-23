/-
Solid tori round a component of a link on which an arc ends.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Tongue
import Canon.Lemmas.FurtherProofs.SingularModel.ModelMap

/-!
# Solid tori round the end of an arc

A link in the 3-sphere has an arc, which ends on one of its components.  Two complex functions
describe them.  In a solid torus round this component the functions are the coordinates, and the arc
is a radius.

## Main definition

* `FurtherProofs.SingularModel.IsRingTube`
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set SingularInstanton

namespace FurtherProofs.SingularModel

open SingularCube (tonguePoint)

/-- The solid torus `τ` goes round the component of the link on which the arc ends, and the arc is a
radius of it.  The map `Ψ` describes the link and the arc, and in the solid torus it is the pair of
the two coordinates, up to positive factors and a conjugation. -/
structure IsRingTube {n : ℕ} (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Ψ : ℍ[ℝ] → ℂ × ℂ) (τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop where
  isModelMap : IsModelMap Γ Ψ
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ
  injective : Injective τ
  preserves : (Orientation.euclidean 3).Preserves (sphereOrientation 3)
    fun p => τ (tonguePoint 1 p)
  mem_carrier_iff (x : Circle × ℂ) : τ x ∈ Γ.link.carrier ↔ x.2 = 0
  mem_arc_iff (x : Circle × ℂ) : τ x ∈ Γ.arc '' Icc 0 1 ↔ x.1 = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ x.2 = r
  eventually_mem : ∀ᶠ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 in 𝓝ˢ (closure (range τ)),
    toQuaternion y ∈ Γ.complement → Ψ (toQuaternion y) ∈ twoCone
  exists_eq : ∃ (σ : ℂ →ₐ[ℝ] ℂ) (b c : Circle × ℂ → ℝ),
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ b ∧ ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ c ∧
      ∀ x, 0 < b x ∧ 0 < c x ∧ Ψ (toQuaternion (τ x)) = (b x * σ x.2, c x * (x.1 : ℂ))

end FurtherProofs.SingularModel
