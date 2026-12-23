/-
The fundamental group of a union along an incompressible surface has no torsion.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamUnion
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.TorsionFree

/-!
# The group of a union has no torsion

Let a closed three-manifold be the union of two irreducible manifolds along their boundary, whose
fundamental groups inject in theirs.  If the group of one of the two is infinite, then the group of
the union has no elements of finite order.

## Main results

* `UniversalPairing.eq_one_of_isOfFinOrder_union`
-/

open scoped Manifold
open Function BordismB Manifold FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {i : A.carrier → X.carrier} {j : B.carrier → X.carrier}

/-- **The group of a union along an incompressible surface has no torsion.** -/
theorem eq_one_of_isOfFinOrder_union [ConnectedSpace X.carrier] (h : A.IsUnionAlong B a b X i j)
    (hA : Manifold3.IsIrreducible A.carrier) (hB : Manifold3.IsIrreducible B.carrier)
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) (x : A.carrier)
    [Infinite (FundamentalGroup A.carrier x)] {y : X.carrier} {g : FundamentalGroup X.carrier y}
    (hg : IsOfFinOrder g) : g = 1 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SecondCountableTopology X.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : Infinite (FundamentalGroup X.carrier y) := Infinite.of_injective _
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ y).injective.comp
      ((injective_map_union h hSA hSB).1 x))
  exact Geometrisation.eq_one_of_isOfFinOrder ⟨X.orientation⟩
    (isIrreducible_of_isUnionAlong h hA hB hSA hSB) hg

end UniversalPairing
