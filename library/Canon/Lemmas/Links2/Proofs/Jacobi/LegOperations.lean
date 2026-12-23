/-
Operations on uni-trivalent graphs with named legs: the proofs and the official ones.
-/
import Canon.Aarhus.Proofs.Struts
import Canon.Lemmas.Links2.Proofs.Jacobi.Contract
import Canon.Lemmas.Links2.Proofs.Jacobi.JoinLegs
import Canon.Published2.JacobiDiagram.GlueLegs
import Canon.Published2.JacobiDiagram.Strut

/-!
# Joining legs, disjoint unions and struts

The proofs join two legs of a graph, or many legs in pairs; both are the official gluing of legs
along an involution, which fixes the legs that remain.  The disjoint unions of graphs agree, and so
do the disjoint unions of struts.

## Main statements

* `Published2.Links.LegOperations.toLegged_joinLegs_exchange`: joining the two last legs.
* `Published2.Links.LegOperations.toLegged_joinLegs_extend`: joining legs in pairs.
* `Published2.Links.LegOperations.toLegged_disjointUnion`: disjoint unions.
* `Published2.Links.LegOperations.toLegged_struts`: struts.
-/

open Canon.FiniteType

namespace Published2.Links.LegOperations

variable {V W J L M : Type}

/-- **Joining the two last legs** of a graph is the official gluing along the involution that
exchanges them and fixes the other legs. -/
theorem toLegged_joinLegs_exchange [DecidableEq V] [DecidableEq L] [Fintype L]
    (D : _root_.Jacobi.Diagram V (L ⊕ Fin 2)) :
    (Published2.JacobiDiagram.joinLegs D (LegContraction.exchange L)
        LegContraction.exchange_exchange).toLegged =
      (LeggedGraph.contract D.toLegged).mapLegs (LegContraction.remaining L) :=
  haveI := D.finite_vertices
  LegContraction.toLegged_glue D

/-- **Joining the legs `J` in pairs**, along an involution `σ` without fixed points, is the official
gluing along the involution that is `σ` on `J` and fixes the other legs. -/
theorem toLegged_joinLegs_extend [DecidableEq V] [Fintype V] [DecidableEq J] [Fintype J]
    [DecidableEq L] [Fintype L] (D : _root_.Jacobi.Diagram V (J ⊕ L)) {σ : Equiv.Perm J}
    (hσ : Function.Involutive σ) (hne : ∀ j, σ j ≠ j) :
    (Published2.JacobiDiagram.joinLegs D (JoinLegs.extend L σ)
        (JoinLegs.extend_extend hσ)).toLegged =
      (LeggedGraph.joinLegs D.toLegged σ hσ hne).mapLegs (JoinLegs.remaining hne L) :=
  JoinLegs.toLegged_glue hσ hne D

/-- **The disjoint unions of graphs with named legs agree.** -/
theorem toLegged_disjointUnion (D : _root_.Jacobi.Diagram V L) (E : _root_.Jacobi.Diagram W M) :
    (Published2.JacobiDiagram.disjointUnion D E).toLegged = D.toLegged.union E.toLegged :=
  D.toLegged_sum E

/-- **The disjoint unions of numbered struts agree.** -/
theorem toLegged_struts (m : ℕ) :
    (Published2.JacobiDiagram.struts (Fin m)).toLegged = LeggedGraph.struts m :=
  rfl

end Published2.Links.LegOperations
