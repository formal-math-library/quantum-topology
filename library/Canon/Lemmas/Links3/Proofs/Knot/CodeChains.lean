import Canon.Lemmas.Links3.Proofs.Knot.CodeBoundary
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.EulerFormula
import Canon.Published3.CombinatorialMap.ChainComplex

/-!
# The chain complex of a diagram code

The code of an unoriented link diagram is the combinatorial map `Published3.Links.codeMap` of the
surface that it fills. The real chains of edges, the circulations and the differences of functions
on the faces that the proofs use on a code, and the chains modulo two, are the chain complex of this
map. The flow out of a crossing is minus the boundary, as a boundary counts what arrives.

## Main results

* `Published3.Links.CodeChains.signedChains_eq`, `edgeChains_eq`: the chains of edges.
* `Published3.Links.CodeChains.signedBoundary_eq`, `circulations_eq`: boundaries and cycles.
* `Published3.Links.CodeChains.faceDifference_eq`, `faceBoundary_eq`: the boundaries of faces.
-/

namespace Published3.Links.CodeChains

open CombinatorialMap

variable (D : Canon.UnorientedDiagram)

/-- The real chains of edges of a code are those of its combinatorial map. -/
theorem signedChains_eq : D.signedChains = edgeChains ℝ (codeMap D) :=
  rfl

/-- The chains of edges modulo two of a code are those of its combinatorial map. -/
theorem edgeChains_eq : D.edgeChains = edgeChains (ZMod 2) (codeMap D) := by
  ext z
  exact forall_congr' fun x => by rw [CharTwo.neg_eq]; rfl

/-- The flow out of the crossings is minus the boundary of the chain. -/
theorem signedBoundary_eq (z : D.signedChains) :
    D.signedBoundary z = -boundary ℝ (codeMap D) z := by
  ext c
  change ∑ s, z.1 (c, s) = -∑ x with x.1 = c, z.1 (D.edge x)
  simp only [z.2 _, Finset.sum_neg_distrib, neg_neg, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- The circulations of a code are the cycles of its combinatorial map. -/
theorem circulations_eq :
    D.circulations = (cycleSpace ℝ (codeMap D)).map (edgeChains ℝ (codeMap D)).subtype := by
  have h : LinearMap.ker D.signedBoundary = cycleSpace ℝ (codeMap D) := by
    ext z
    rw [LinearMap.mem_ker, signedBoundary_eq, neg_eq_zero]
    rfl
  rw [← h]
  rfl

/-- The difference of a function of the faces across an edge is the coboundary for the dual map, the
edge taken from its other end. -/
theorem faceDifference_eq (f : Quotient D.faceSetoid → ℝ) :
    D.faceDifference f = -(coboundary ℝ (codeMap D).dual f).1 := by
  ext x
  change f (Quotient.mk'' (D.edge x)) - f (Quotient.mk'' x) =
    -(f (Quotient.mk'' (D.edge (D.edge x))) - f (Quotient.mk'' (D.edge x)))
  rw [D.edge_edge, neg_sub]

/-- The difference of a function of the faces across the edges is the boundary of the function. -/
theorem faceDifference_eq_faceBoundary (f : Quotient D.faceSetoid → ℝ) :
    D.faceDifference f = (faceBoundary ℝ (codeMap D) f).1 := by
  ext x
  change f (Quotient.mk'' (D.edge x)) - f (Quotient.mk'' x) =
    f (Quotient.mk'' (D.edge x)) - f (Quotient.mk'' (D.edge (D.edge x)))
  rw [D.edge_edge]

/-- The boundaries of sets of faces modulo two are those of the combinatorial map. -/
theorem faceBoundary_eq (f : Quotient D.faceSetoid → ZMod 2) :
    D.faceBoundary f = (faceBoundary (ZMod 2) (codeMap D) f).1 := by
  ext x
  have h : (Quotient.mk'' (D.turn x) : Quotient D.faceSetoid) = Quotient.mk'' (D.edge x) :=
    Quotient.sound (.symm _ _ (.rel _ _ (Or.inl (congrArg D.turn (D.edge_edge x)))))
  change f (Quotient.mk'' x) + f (Quotient.mk'' (D.turn x)) =
    f (Quotient.mk'' (D.edge x)) - f (Quotient.mk'' (D.edge (D.edge x)))
  rw [h, D.edge_edge, CharTwo.sub_eq_add, add_comm]

end Published3.Links.CodeChains
