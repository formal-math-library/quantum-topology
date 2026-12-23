/-
The theta graph in the two forms.
-/
import Canon.Lemmas.Links2.Proofs.JacobiDiagrams.CrossProductWeight
import Canon.Published2.JacobiDiagram.Theta

/-!
# The theta graph

In the theta graph `Canon.FiniteType.thetaGraph` the three edges meet both vertices in the same
cyclic order, and in `Published2.JacobiDiagram.theta`, which is drawn in the plane, in opposite
orders.  So the one is the other with the cyclic order at one vertex reversed.  The classes of the
two graphs modulo AS are negatives of each other, and the graphs are not isomorphic.

## Main statements

* `Published2.Links.JacobiDiagrams.ofLegged_thetaGraph`: the comparison of the graphs.
* `Published2.Links.JacobiDiagrams.trivalentSpaceEquiv_thetaGraph`: the classes.
* `Published2.Links.JacobiDiagrams.isEmpty_thetaGraph_iso`: the graphs are not isomorphic.
-/

noncomputable section

open Canon.FiniteType (JacobiModule thetaGraph)
open Canon.FiniteType.LeggedGraph (ofDiagram)
open Jacobi (Diagram Space)
open Published2.JacobiDiagram (theta)

namespace Published2.Links.JacobiDiagrams

/-- The theta graph of the proofs has no legs. -/
theorem bijective_thetaGraph_colour : Function.Bijective thetaGraph.colour :=
  ⟨fun i => i.elim0, fun x => x.elim⟩

/-- The theta graph of the proofs is the theta graph with the cyclic order at one of its two
vertices reversed. -/
theorem ofLegged_thetaGraph : Diagram.ofLegged (ofDiagram thetaGraph bijective_thetaGraph_colour) =
    theta.conj (Equiv.swap (.inl (1, 1)) (.inl (1, 2))) := by
  refine Diagram.ext ?_
  rintro (⟨v, i⟩ | l)
  · refine Eq.trans (b := .inl (v.rev, i)) rfl ?_
    revert v i
    decide
  · exact l.elim

/-- The classes of the two theta graphs modulo AS and IHX are negatives of each other. -/
theorem trivalentSpaceEquiv_thetaGraph (R : Type) [CommRing R] :
    Jacobi.trivalentSpaceEquiv R (JacobiModule.mk thetaGraph trivial) = -theta.cls R := by
  have h : Space.trivalentEquiv R
      ((Diagram.ofLegged (ofDiagram thetaGraph bijective_thetaGraph_colour)).cls R) =
        JacobiModule.mk thetaGraph trivial := by
    rw [Space.trivalentEquiv_cls, Diagram.toLegged_ofLegged,
      Canon.FiniteType.LeggedGraph.cls_ofDiagram, Canon.FiniteType.TrivalentSpace.ofLegged,
      Canon.FiniteType.weaken_mk]
  refine (AlgEquiv.symm_apply_eq _).2 (h.symm.trans (congrArg _ ?_))
  rw [ofLegged_thetaGraph]
  exact Diagram.cls_swap_slots theta 1 (by decide)

/-- The two theta graphs are not isomorphic as graphs with cyclic orders at the vertices. -/
theorem isEmpty_thetaGraph_iso : IsEmpty (thetaGraph.Iso theta.toLegged.toDiagram) := by
  refine ⟨fun e => ?_⟩
  have h := Canon.FiniteType.JacobiDiagram.crossProductWeight_eq_of_iso e
  rw [Canon.FiniteType.crossProductWeight_thetaGraph, crossProductWeight_toDiagram, theta,
    _root_.Jacobi.stateSum_epsilonInt_theta] at h
  omega

end Published2.Links.JacobiDiagrams
