import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Monoidal
import Canon.Published2.PlanarDiagram

/-!
# Circles of the trace closure

The proofs count the circles of the closure of a planar matching as the classes of the relation that
joins the two ends of each arc, and each bottom point to the top point above it. The official
version closes up the strands one after the other. The two numbers agree for all diagrams with as
many points at the bottom as at the top.
-/

namespace Published2.Links.TemperleyLieb

/-- The number of circles of the closure of a planar matching is the official number of circles of
its trace closure. -/
theorem closureCount_eq_traceCircles {n : ℕ} (D : Canon.PlanarMatching n n) :
    D.closureCount = PlanarDiagram.traceCircles (matchingEquiv n n D) :=
  closureCount_eq D

end Published2.Links.TemperleyLieb
