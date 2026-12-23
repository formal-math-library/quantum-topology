/-
The lower handlebodies of the vertices over one side of a based manifold.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.VertexSide
import Canon.Lemmas.FloerAnalysis.Naturality.IsotopyPushforward

/-!
# Sides and lower handlebodies

The side of a vertex determines the lower handlebody, and diffeomorphisms isotopic to the identity
carry every structure to itself.

## Main results

* `FurtherProofs.FloerNaturality.lowerBody_eq_of_side_eq`
* `FurtherProofs.FloerNaturality.pushesForward_of_isIsotopicToId`
-/

open FloerAnalysis HeegaardFloer

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The lower handlebody of a vertex is the closure of its side. -/
theorem closure_side (n : FloerVertex X f s) : closure n.side.carrier = n.diagram.lowerBody :=
  (MOV.closure_interior_fst (M := X.toClosed)
    n.diagram.isDiagram.complexStructure.isHeegaardSplitting).1

/-- Vertices over one side have one lower handlebody. -/
theorem lowerBody_eq_of_side_eq {n n' : FloerVertex X f s} (h : n.side = n'.side) :
    n.diagram.lowerBody = n'.diagram.lowerBody := by
  rw [← closure_side, h, closure_side]

/-- Diffeomorphisms isotopic to the identity carry every structure to itself. -/
theorem pushesForward_of_isIsotopicToId {d : BasedDiffeomorphism X X} (hd : d.IsIsotopicToId)
    (s : X.SpinClass) : d.PushesForward s s := by
  obtain ⟨i, hi, hiso⟩ := hd
  obtain rfl : i = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hi
  exact hiso.pushesForward (BasedDiffeomorphism.pushesForward_id s)

end FurtherProofs.FloerNaturality

end
