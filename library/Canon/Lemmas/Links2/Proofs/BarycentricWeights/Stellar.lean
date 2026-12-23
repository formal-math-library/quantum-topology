import Canon.Lemmas.Links2.Proofs.BarycentricWeights.Basic
import Canon.QuantumHyperbolic.StateSum.Proofs.StellarWeights
import Canon.SimplicialComplex.Stellar

/-!
# Stellar subdivision of an edge

The proofs subdivide an edge of a triangulated space by changing its barycentric weights.  The new
simplices are those of the official stellar subdivision, and the new weights are the barycentric
coordinates of the same points when the new vertex is the midpoint of the edge.

## Main results

* `Published2.Links.BarycentricWeights.complex_stellar`: the complexes.
* `Published2.Links.BarycentricWeights.sum_stellar`: the coordinates.
-/

open Manifold3

namespace Published2.Links.BarycentricWeights

variable {M : Type*} [TopologicalSpace M] {V : Type*} [DecidableEq V] {W : Weights M V} {a w c : V}
  (haw : a ≠ w) (hca : c ≠ a) (hcw : c ≠ w) (he : {a, w} ∈ W.faces) (hc : {c} ∉ W.faces)

/-- **The complex after the subdivision** is the official stellar subdivision on the edge. -/
theorem complex_stellar :
    complex (W.stellar haw hca hcw he hc) = (complex W).stellarSubdivisionB {a, w} c :=
  PreAbstractSimplicialComplex.ext (Set.ext fun _ => Iff.rfl)

/-- **The weights after the subdivision** are the coordinates of the same point, when the new vertex
is placed at the midpoint of the edge. -/
theorem sum_stellar {E : Type*} [AddCommGroup E] [Module ℝ E] {e : V → E}
    (hm : (2 : ℝ) • e c = e a + e w) (p : M) :
    ∑ v ∈ (W.stellar haw hca hcw he hc).carrier p,
        (W.stellar haw hca hcw he hc).weight v p • e v =
      ∑ v ∈ W.carrier p, W.weight v p • e v := by
  refine (Weights.sum_stellarCarrier haw hc e p).trans ?_
  rw [hm, add_sub_cancel_left, sub_self, smul_zero, add_zero]

end Published2.Links.BarycentricWeights
