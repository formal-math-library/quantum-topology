/-
The parametrisation of the Clifford torus: the proofs and the official notion.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.CliffordPointed
import Canon.Published3.Topology.CliffordTorus

/-!
# The parametrisation of the Clifford torus

The proofs map the torus of two angles to the Clifford torus as a family of circles, one for every
value of the second angle.  This is the official parametrisation.
-/

open HeegaardFloer

namespace Published2.Links.CliffordTorus

/-- The map of the torus of two angles to the three-sphere in the proofs is the official
parametrisation of the Clifford torus. -/
theorem inclusion_eq (p : AngleTorus) :
    FloerAnalysis.CliffordDiagram.inclusion p = Published3.cliffordTorusMap p := by
  refine Subtype.ext ((Manifold3.coe_cliffordLower p.2 p.1).trans (PiLp.ext fun i => ?_))
  fin_cases i <;> exact div_eq_inv_mul _ _

end Published2.Links.CliffordTorus
