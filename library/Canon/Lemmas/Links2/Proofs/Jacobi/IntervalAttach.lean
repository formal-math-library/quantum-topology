import Canon.Lemmas.Links2.Proofs.Jacobi.ConnectedSum
import Canon.Lemmas.Links2.Proofs.Jacobi.Symmetrization
import Canon.Other.Proofs.Lemmas.FiniteType.UniversalWeight.Symmetrisation
import Canon.Published2.LegPlacement

/-!
# Legs attached to an interval

The proofs attach the legs of some colours of an open Jacobi diagram to an interval, in a given
order, with `Canon.FiniteType.JacobiDiagram.intervalAttach`. This is the official
`Published2.LegPlacement.onInterval` at the site of these legs.

## Main result

* `Published2.Links.Jacobi.nonempty_matching_intervalAttach`: the two diagrams are the same.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

variable {S C C' : Type} {f : C → Option C'} {X : Skeleton} {e : S ≃ X.Component ⊕ Option C'}
  {T : TangleDiagram S}

/-- The order of the legs at their site that belongs to an order of the numbered legs. -/
def legOrder {D : JacobiDiagram X C}
    (m : Matching (T.embedSites (isPartialInv_equiv e)) (D.mapColour f))
    (o : Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour) :
    Fin (T.numLegs (e.symm (.inr none))) ≃ {l : T.L // l ∈ T.legs (e.symm (.inr none))} :=
  (finCongr (length_legs_eq_card m)).trans (o.trans (attachedEquiv m))

/-- **Legs attached to an interval**: in a given order of the legs the diagram of the proofs is the
official one. -/
theorem nonempty_matching_intervalAttach [DecidableEq S]
    {e : S ≃ (Skeleton.circles 0).Component ⊕ Option C'} {D : JacobiDiagram (Skeleton.circles 0) C}
    (m : Matching (T.embedSites (isPartialInv_equiv e)) (D.mapColour f))
    (o : Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour) :
    Nonempty (Matching ((LegPlacement.onInterval T (e.symm (.inr none)) (legOrder m o)).embedSites
      (isPartialInv_equiv ((e.trans (addCircleSites _ C')).trans
        (intervalToCircle.symm.sumCongr (Equiv.refl C'))))) (D.intervalAttach f o)) := by
  have hl : (List.ofFn fun i => (legOrder m o i).1).Perm (T.legs (e.symm (.inr none))) :=
    (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2
      (Subtype.val_injective.comp (legOrder m o).injective)) (T.legs_nodup _)).2 fun a =>
      List.mem_ofFn.trans ⟨fun ⟨i, h⟩ => h ▸ (legOrder m o i).2,
        fun h => ⟨(legOrder m o).symm ⟨a, h⟩,
          congrArg Subtype.val ((legOrder m o).apply_symm_apply ⟨a, h⟩)⟩⟩
  have hlo : (List.ofFn fun i => (legOrder m o i).1).map m.leg =
      List.ofFn fun i => .inr (o i).1 := by
    refine List.map_ofFn.trans (List.ext_getElem ?_ fun i h h' => ?_)
    · exact List.length_ofFn.trans ((length_legs_eq_card m).trans List.length_ofFn.symm)
    · rw [List.getElem_ofFn, List.getElem_ofFn]
      exact m.leg.apply_symm_apply (.inr _)
  obtain ⟨m'⟩ := nonempty_matching_attachLegs m o hl hlo
  exact JacobiStack.nonempty_matching_mapSkeleton m' intervalToCircle.symm

end Published2.Links.Jacobi
