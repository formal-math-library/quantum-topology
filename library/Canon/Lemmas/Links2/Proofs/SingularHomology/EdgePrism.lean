import Canon.Lemmas.SingularHomology.AffineRelativeHomotopy
import Canon.Published2.SingularHomology.Prism

/-!
# The prism over an edge and the prism operator

`TupleComplex.edgePrism` is the chain of the two triangles, as lists of vertices, into which the
quadrilateral swept by a moving edge is cut.  It is the official prism operator for lists of two
vertices, and the official prism operator of a homotopy on singular edges is given by it.

## Main results

* `Published2.Links.SingularHomology.edgePrism_eq`: the edge prism is the official prism operator on
  lists of vertices.
* `Published2.Links.SingularHomology.prismOperator_single_edge`: the prism operator of a homotopy on
  a singular edge.
-/

open CategoryTheory Opposite Simplicial TupleComplex Published2.SingularHomology

universe u

noncomputable section

namespace Published2.Links.SingularHomology

/-- **The prism over an edge.**  For all vertices, the edge prism is the official prism operator on
lists of vertices. -/
theorem edgePrism_eq {V : Type*} (v w : Fin 2 → V) :
    edgePrism (v 0) (v 1) (w 0) (w 1) = Prism.operator (fun t => Finsupp.single t 1) v w := by
  have h0 : Prism.vertices v w 0 = ![v 0, w 0, w 1] := by
    funext j; fin_cases j <;> rfl
  have h1 : Prism.vertices v w 1 = ![v 0, v 1, w 1] := by
    funext j; fin_cases j <;> rfl
  rw [Prism.operator, Fin.sum_univ_two, h0, h1]
  simp [edgePrism, tri, sub_eq_add_neg]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}

/-- **The prism operator on edges.**  The official prism operator of a homotopy sends a singular
edge to the edge prism with the vertices of the prism over the standard edge, each list of vertices
being read as an affine triangle in this prism and mapped by the homotopy. -/
theorem prismOperator_single_edge (F : f.Homotopy g)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    prismOperator ℤ F 1 (Finsupp.single s 1 : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ →₀ ℤ) =
      ((edgePrism (0, 0) (0, 1) (1, 0) (1, 1)).mapDomain fun t =>
        ((TopCat.of Y).toSSetObjEquiv (op ⦋2⦌)).symm
          (F.toContinuousMap.comp (((ContinuousMap.id unitInterval).prodMap
            ((TopCat.of X).toSSetObjEquiv (op ⦋1⦌) s)).comp (prismSimplex t))) :
        (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌ →₀ ℤ) := by
  refine (Finsupp.linearCombination_single (R := ℤ)
    (M := (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌ →₀ ℤ) 1 s).trans ?_
  rw [one_smul, edgePrism_eq (fun k : Fin 2 => ((0 : Fin 2), k)) fun k => (1, k), Prism.operator,
    Prism.operator, Finsupp.mapDomain_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finsupp.mapDomain.addMonoidHom_apply, map_zsmul, Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.mapDomain_single]

end Published2.Links.SingularHomology
