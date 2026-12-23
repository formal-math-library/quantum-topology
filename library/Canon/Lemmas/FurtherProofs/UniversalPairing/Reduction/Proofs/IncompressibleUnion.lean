/-
Unions of irreducible manifolds along an incompressible surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Connected
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Proofs.Sphere

/-!
# Unions without spheres

Let `A` and `B` be connected irreducible three-manifolds bounded by a surface `S`, and let only the
contractible loops of `S` be contractible in `A` or in `B`.  If a component of `S` is not a sphere,
then the union of `A` and `B` is connected and irreducible, and it is not a sphere.

## Main results

* `UniversalPairing.isIrreducible_union`
-/

open scoped Manifold ContDiff
open Set Function Topology Metric BordismB Manifold FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S} {X : ClosedOrientedManifold 3}

/-- **The union of connected irreducible manifolds along an incompressible surface** which does not
consist of spheres is connected, irreducible and no sphere. -/
theorem isIrreducible_union [ConnectedSpace A.carrier] [ConnectedSpace B.carrier]
    (hA : Manifold3.IsIrreducible A.carrier) (hB : Manifold3.IsIrreducible B.carrier)
    (hSA : ∀ p l, FundamentalGroup.map (boundaryInclusion A) p l = 1 → l = 1)
    (hSB : ∀ p l, FundamentalGroup.map (boundaryInclusion B) p l = 1 → l = 1) {p : S.carrier}
    (hp : IsEmpty (connectedComponent p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hX : A.IsUnion B X) :
    ConnectedSpace X.carrier ∧ Manifold3.IsIrreducible X.carrier ∧
      IsEmpty (X.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have : Nonempty S.carrier := ⟨p⟩
  have h1 := fun p => (injective_iff_map_eq_one (FundamentalGroup.map (boundaryInclusion A) p)).2
    (hSA p)
  have h2 := fun p => (injective_iff_map_eq_one (FundamentalGroup.map (boundaryInclusion B) p)).2
    (hSB p)
  refine ⟨connectedSpace_union hX, ?_⟩
  obtain ⟨a, b, i, j, h⟩ := hX
  refine ⟨isIrreducible_of_isUnionAlong h hA hB h1 h2, ⟨fun e => ?_⟩⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace X.carrier := e.toHomotopyEquiv.simplyConnectedSpace
  exact not_isEmpty_iff.2 (nonempty_homeomorph_sphere_of_isUnionAlong h h1 h2 p) hp

end UniversalPairing
