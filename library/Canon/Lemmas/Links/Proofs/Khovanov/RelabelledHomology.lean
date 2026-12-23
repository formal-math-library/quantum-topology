import Canon.Lemmas.Khovanov.Transverse.ShiftedClass
import Canon.Published.Khovanov.RelabelledHomology

/-!
# The isomorphism between the Khovanov homologies of two codes of one link diagram

Two codes of one link diagram have isomorphic Khovanov homologies. The isomorphism is defined as
`KhovanovB.bracketHomologyEquivOfIso`, from the second code to the first, and as
`Published.Khovanov.relabelHomology`, from the first code to the second. The two maps are inverse to
each other.

## Main results

* `Published.Links.RelabelledHomology.isoEquiv_eq_mapState`: the bijections between the enhanced
  states of the two codes agree.
* `Published.Links.RelabelledHomology.bracketHomologyEquivOfIso_eq`: the isomorphisms agree.
-/

open Diagram KhovanovB Published.Khovanov

namespace Published.Links.RelabelledHomology

universe u

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- The enhanced states of two codes correspond by `KhovanovB.EnhancedState.isoEquiv` as by
`Published.Khovanov.mapState`. -/
theorem isoEquiv_eq_mapState (h : D.IsIsoVia D' e r) (x : EnhancedState D) :
    EnhancedState.isoEquiv h x = mapState h x := by
  refine (EnhancedState.eq_iff_label _ _).2 ⟨rfl, fun d => ?_, fun l => ?_⟩
  · obtain ⟨d, rfl⟩ := h.dartEquiv.surjective d
    exact (EnhancedState.isoEquiv_label h x (D.edgeOf d)).trans (mapState_label_dart h x d).symm
  · exact EnhancedState.isoEquiv_label h x (Sum.inr (Fin.cast h.loops_eq.symm l))

/-- For a relabelling from a code `D` to a code `D'`, the isomorphism
`KhovanovB.bracketHomologyEquivOfIso` from the homology of the bracket of `D'` to that of `D` is the
inverse of the isomorphism `Published.Khovanov.relabelHomology` from that of `D` to that of `D'`. -/
theorem bracketHomologyEquivOfIso_eq (R : Type u) [CommRing R] (h : D.IsIsoVia D' e r)
    (hD : D.IsPlanar) (i j : ℤ) :
    bracketHomologyEquivOfIso R h hD rfl rfl = (relabelHomology R h i j).symm := by
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (relabelHomology R h i j).surjective x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine .trans ?_ (LinearEquiv.symm_apply_apply _ _).symm
  refine bracketHomologyEquivOfIso_mk R h hD rfl rfl (relabelCycles R h i j z) z fun S => ?_
  rw [isoEquiv_eq_mapState, coe_relabelCycles, relabelChains_apply_mapState]
  rfl

end Published.Links.RelabelledHomology
