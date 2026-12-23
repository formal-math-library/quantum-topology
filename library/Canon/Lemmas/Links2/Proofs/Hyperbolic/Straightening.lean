/-
Straightening with moved vertices, in the proofs and officially.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.MovedVertices
import Canon.Lemmas.Links3.Proofs.Hyperbolic.StraightSimplices

/-!
# Straightening with moved vertices

The proofs move the vertices of a singular simplex of the upper half-space by a map `φ` of the
points and take the straight simplex on the moved vertices. The isometry to the hyperboloid carries
it to the official straight simplex on the images of the vertices, for every map `φ` and every
singular simplex or chain.

## Main results

* `Published2.Links.Straightening.toSheet_comp_straightenTo`: singular simplices.
* `Published2.Links.Straightening.push_straightenToChain`: singular chains.
-/

open Finsupp SingularSubdivision
open Published3.Links.StraightSimplices (toSheet sheetMap toSheet_comp_straightSimplex)

namespace Published2.Links.Straightening

variable {n : ℕ} (φ : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace)

/-- **Singular simplices with moved vertices.** In the hyperboloid the simplex of the proofs is the
official straight simplex whose vertices are the images under `φ` of those of `σ`. -/
theorem toSheet_comp_straightenTo (σ : C(Splx n, Hyperbolic.UpperHalfSpace)) :
    sheetMap.comp (LowDimensionalTopology.Tower.straightenTo φ σ) =
      Published3.Hyperbolic.straightSimplex fun i => toSheet (φ (σ (stdSimplex.vertex i))) :=
  toSheet_comp_straightSimplex _

/-- **Singular chains with moved vertices.** In the hyperboloid the chain of the proofs has the
official straight simplices of the moved vertices in the place of the singular simplices. -/
theorem push_straightenToChain (c : SChain Hyperbolic.UpperHalfSpace n) :
    push sheetMap n (LowDimensionalTopology.Tower.straightenToChain φ n c) = mapDomain (fun σ =>
      Published3.Hyperbolic.straightSimplex fun i => toSheet (φ (σ (stdSimplex.vertex i)))) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd, mapDomain_add]
  | single σ a =>
    rw [LowDimensionalTopology.Tower.straightenToChain_single, push_single, toSheet_comp_straightenTo,
      mapDomain_single]

end Published2.Links.Straightening
