import Canon.Lemmas.TopologicalTheories.Subfactor.Weeds.VertexProduct
import Canon.Lemmas.Links3.Proofs.LambdaLattice.PrincipalLevels
import Canon.Published3.LambdaLattice.FusionMultiplicity

/-!
# Products of vertices of the principal graph

The proofs about subfactors of small index count how often a vertex occurs in the product of a
vertex of even depth and another vertex. This is the official fusion multiplicity.

## Main result

* `Published3.Links.TracialLattice.productCount_eq_fusionMultiplicity`.
-/

namespace Published3.Links.TracialLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- **Products of vertices.** For a vertex `v` of even depth, the number of times that `w` occurs in
the product of `v` and `x` is the fusion multiplicity. -/
theorem productCount_eq_fusionMultiplicity (L : LambdaLattice 𝔄) {v : L.PrincipalVertex}
    (hv : Even v.1) (x w : L.PrincipalVertex) :
    FarTopology.Subf.productCount L v x w =
      Published3.TracialLattice.fusionMultiplicity L v x w := by
  classical
  have hw : w ∈ L.levelVertices (v.1 + x.1) ↔
      w ∈ Published3.TracialLattice.levelVertices L (v.1 + x.1) :=
    Set.ext_iff.1 (coe_levelVertices L _) w
  have hs : L.shiftPow (v.1 / 2) x.2.out.1 =
      (Published3.TracialLattice.twoShift L)^[v.1 / 2] x.2.out.1 := L.shiftPow_apply _ _
  rw [FarTopology.Subf.productCount, Published3.TracialLattice.fusionMultiplicity, hs]
  simp only [hw, hv, true_and]

end Published3.Links.TracialLattice
