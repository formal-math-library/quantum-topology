import Canon.Lemmas.Links3.Proofs.AlgebraicTopology.PointedSimplex
import Canon.Published3.SimplicialSet.HomotopyComparison

/-!
# The class of a sphere of a simplicial set

The proofs about the homotopy groups of the realization of a Kan complex send a simplex whose faces
are all degenerate at a vertex to the class of its characteristic map.  Such simplices are the maps
`(Δ[n + 1], ∂Δ[n + 1]) ⟶ (X, v)`, and the class is the value of the comparison map from the
simplicial homotopy set to the homotopy group of the realization.

## Main results

* `Published3.Links.SphereClass.sphereClass_eq`: the two classes agree.
-/

open CategoryTheory Simplicial SSet

universe u

namespace Published3.Links.SphereClass

variable {X : SSet.{u}} {n : ℕ} {v : X _⦋0⦌}

/-- **The class of a sphere** at a vertex is the image of the simplicial homotopy class of the
pointed simplex under the comparison map to the homotopy group of the realization. -/
theorem sphereClass_eq (s : {s : X _⦋n + 1⦌ // IsSphere v s}) :
    sphereClass s =
      simplicialHomotopyToTop X (n + 1) v (PointedSimplex.equiv s).homotopyClass :=
  congrArg (Quotient.mk _) (GenLoop.ext _ _ fun c =>
    congrArg (fun t : X _⦋n + 1⦌ => simplexMap t (SimplexCube.cubeSimplex (n + 1) c))
      (yonedaEquiv.apply_symm_apply s.1).symm)

end Published3.Links.SphereClass
