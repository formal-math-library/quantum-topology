import Canon.Diagram.Prime
import Canon.Lemmas.FurtherNotions.PrimeDiagram.Plane

/-!
# Prime codes by closed curves

* `FurtherNotions.PrimeDiagram.isPrime_iff_forall_closedCurve`: the code of a plane diagram is prime
  exactly when each closed curve that crosses the diagram twice has a side without crossings.
-/

open Diagram Set

namespace FurtherNotions.PrimeDiagram

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n}

/-- **Prime diagrams.** The code `P` of the plane diagram `D` is prime exactly when every smooth
simple closed curve `C` in the plane that meets `D` transversally in exactly two points, neither of
them a crossing, has no crossing of `D` on one of its sides. -/
theorem isPrime_iff_forall_closedCurve (h : P.Presents o D) :
    P.IsPrime ↔ ∀ C : PlaneDiagram 1, C.crossings = ∅ →
      ((⋃ i, range (D i)) ∩ range (C 0)).ncard = 2 →
      (∀ i s t, D i s = C 0 t → D i s ∉ D.crossings ∧
        LinearIndependent ℝ ![deriv (D i) s, deriv (C 0) t]) →
      ∃ x ∉ range (C 0), Disjoint (connectedComponentIn (range (C 0))ᶜ x) D.crossings :=
  isPrime_iff_forall_curve h

end FurtherNotions.PrimeDiagram
