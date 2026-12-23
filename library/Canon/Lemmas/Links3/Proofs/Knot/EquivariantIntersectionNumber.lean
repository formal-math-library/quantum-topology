/-
The homological equivariant index is the equivariant intersection number.
-/
import Canon.Lemmas.Knot.Blanchfield.IndexCount
import Canon.Published3.Knot.EquivariantIntersectionNumber

/-!
# The equivariant index of a curve and a surface

In the infinite cyclic covering of a knot complement the proofs about the Blanchfield pairing use
the Laurent polynomial `∑ₖ (α · tᵏ c) Tᵏ` of homological intersection numbers, which needs no
general position. For chains in general position it is the equivariant intersection number, which
counts the common points with signs.

## Main results

* `Published3.Links.equivariantIndex_eq_equivariantIntersectionNumber`: the comparison.
-/

open AlgebraicTopology Metric
open scoped Manifold

namespace Published3.Links

/-- For chains in general position, where the equivariant intersection number has its meaning, it
is the equivariant index, the polynomial of the homological intersection numbers with the
translates. -/
theorem equivariantIndex_eq_equivariantIntersectionNumber
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E : Type}
    [TopologicalSpace E] {p : E → K.complement} {t : E ≃ₜ E} (hp : IsInfiniteCyclicCovering p t)
    {α : singularChain E 1} {c : singularChain E 2}
    (h : Knot.InGeneralPosition (fun e => ((p e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))) t α c) :
    Knot.equivariantIndex hp α c = equivariantIntersectionNumber hp α c :=
  (Knot.intersectionPolynomial_eq_equivariantIndex hp α c h).2.symm

end Published3.Links
