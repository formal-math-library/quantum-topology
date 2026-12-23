import Canon.Lemmas.Khovanov.Torsion.Mirror
import Canon.Lemmas.Khovanov.Transverse.LabelAtTransport
import Canon.Published3.Khovanov.IsotopyMap

/-!
# Chains carried along an isotopy of codes

The chain map of an isotopy of codes takes the value of a chain at an enhanced state to the enhanced
state that the isotopy makes of it, with a sign for the reordering of the crossings.  A relabelling
of codes is such an isotopy.

## Main definitions

* `Published3.Links.IsotopyMap.ofIsIsoVia`: the isotopy of a relabelling.

## Main results

* `Published3.Links.IsotopyMap.isotopyMap_apply`: the values of the chain map.
-/

namespace Published3.Links.IsotopyMap

open Diagram KhovanovB Published3.Khovanov

variable {D D' : PD}

/-- An isotopy carries only one enhanced state to a given one. -/
theorem eq_of_carries {φ : CodeIsotopy D D'} {S S' : EnhancedState D} {T : EnhancedState D'}
    (h : φ.Carries S T) (h' : φ.Carries S' T) : S = S' :=
  (EnhancedState.eq_iff_label _ _).2 ⟨funext fun c => (h.1 c).symm.trans (h'.1 c),
    fun d => (h.2.1 d.1 d.2).symm.trans (h'.2.1 d.1 d.2),
    fun l => (h.2.2 l).symm.trans (h'.2.2 l)⟩

/-- **The values** of a chain carried along an isotopy. -/
theorem isotopyMap_apply {R : Type*} [CommRing R] {φ : CodeIsotopy D D'} {S : EnhancedState D}
    {T : EnhancedState D'} (h : φ.Carries S T) (z : EnhancedState D → R) :
    isotopyMap R φ z T = CubeRelabel.reorderSign φ.crossing S.state * z S := by
  refine (Finset.sum_eq_single S (fun S' _ hS' => ?_)
    fun hS => absurd (Finset.mem_univ _) hS).trans ?_
  · exact mul_eq_zero_of_right _ (if_neg fun h' => hS' (eq_of_carries h' h))
  · exact (congrArg (z S * ·) (if_pos h)).trans (mul_comm _ _)

variable {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- A relabelling of codes, as an isotopy that keeps the order of the components without
crossings. -/
def ofIsIsoVia (h : D.IsIsoVia D' e r) : CodeIsotopy D D' :=
  ⟨e, r, finCongr h.loops_eq, h.2.1, h.2.2⟩

/-- The isotopy of a relabelling carries the enhanced states as the relabelling does. -/
theorem carries_isoEquiv (h : D.IsIsoVia D' e r) (S : EnhancedState D) :
    (ofIsIsoVia h).Carries S (EnhancedState.isoEquiv h S) :=
  ⟨EnhancedState.state_isoEquiv h S, fun c i => EnhancedState.labelAt_isoEquiv_inl h S (c, i),
    fun l => EnhancedState.labelAt_isoEquiv_inr h S l _ rfl⟩

/-- The inverse relabelling carries the enhanced states back. -/
theorem carries_symm (h : D.IsIsoVia D' e r) {S : EnhancedState D} {T : EnhancedState D'}
    (hS : (ofIsIsoVia h).Carries S T) : (ofIsIsoVia h.symm).Carries T S := by
  refine ⟨fun c => ?_, fun c i => ?_, fun l => (hS.2.2 (Fin.cast h.loops_eq.symm l)).symm⟩
  · exact (hS.1 (e.symm c)).symm.trans (congrArg T.state (e.apply_symm_apply c))
  · refine (hS.2.1 (e.symm c) (i + -r (e.symm c))).symm.trans (congrArg (T.labelAt ∘ .inl) ?_)
    exact Prod.ext (e.apply_symm_apply c) (neg_add_cancel_right i (r (e.symm c)))

/-- The composite of two relabellings carries the enhanced states as they do. -/
theorem carries_trans {D'' : PD} {e' : D'.Crossing ≃ D''.Crossing} {r' : D'.Crossing → ZMod 4}
    (h : D.IsIsoVia D' e r) (h' : D'.IsIsoVia D'' e' r') {S : EnhancedState D}
    {T : EnhancedState D'} {U : EnhancedState D''} (hS : (ofIsIsoVia h).Carries S T)
    (hT : (ofIsIsoVia h').Carries T U) : (ofIsIsoVia (h.trans h')).Carries S U := by
  refine ⟨fun c => (hT.1 (e c)).trans (hS.1 c), fun c i => ?_,
    fun l => (hT.2.2 (Fin.cast h.loops_eq l)).trans (hS.2.2 l)⟩
  refine Eq.trans ?_ ((hT.2.1 (e c) (i + r c)).trans (hS.2.1 c i))
  exact congrArg (fun j => U.labelAt (.inl (e' (e c), j))) (add_assoc i (r c) (r' (e c))).symm

/-- A relabelling carries the mirror images of enhanced states as it does the enhanced states. -/
theorem carries_mirror (h : D.IsIsoVia D' e r) {S : EnhancedState D} {T : EnhancedState D'}
    (hS : (ofIsIsoVia h).Carries S T) :
    (ofIsIsoVia h.mirror).Carries (mirrorState S) (mirrorState T) :=
  ⟨fun c => congrArg (!·) (hS.1 c), fun c i => (mirrorState_label_dartCircle T _).trans
    ((congrArg (!·) (hS.2.1 c i)).trans (mirrorState_label_dartCircle S (c, i)).symm),
    fun l => congrArg (!·) (hS.2.2 l)⟩

end Published3.Links.IsotopyMap
