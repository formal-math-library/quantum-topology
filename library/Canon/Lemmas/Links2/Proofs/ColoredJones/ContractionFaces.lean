/-
The boundary walk of a contraction state and the face permutation of a ribbon graph.
-/
import Canon.Lemmas.ColoredJones.Tail.ContractionState
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# The faces of a contraction state

The state sums of the coloured Jones polynomial are contracted on maps some darts of which may be
inert: `ColoredJones.Tail.ContractionState` has a rotation and a pairing of its darts, and the
pairing fixes the inert darts. When the pairing is an involution and the rotation fixes the inert
darts too, the other darts with the reversed rotation form an official ribbon graph
`CombinatorialMap`. The boundary walk `ColoredJones.Tail.ContractionState.facePerm` is the face
permutation `CombinatorialMap.facePerm` on these darts and fixes the inert ones.

## Main definitions

* `Published2.Links.ContractionState.IsMap`: the two conditions, which hold for all the states that
  are contracted.
* `Published2.Links.ContractionState.toRibbonGraph`: the ribbon graph of the darts that are not
  inert.

## Main results

* `Published2.Links.ContractionState.facePerm_eq`: the boundary walk is the face permutation.
* `Published2.Links.ContractionState.facePerm_eq_of_ribbonGraph`: the face permutation of every
  ribbon graph is a boundary walk.
-/

open Equiv
open ColoredJones.Tail (ContractionState)

namespace Published2.Links.ContractionState

variable {G G' R R' : Type*}

/-- The pairing of the darts is an involution, and the rotation fixes its fixed points, the inert
darts. -/
structure IsMap (P : ContractionState G R) : Prop where
  flip_flip : ∀ y, P.flip (P.flip y) = y
  rot_of_flip_eq : ∀ y, P.flip y = y → P.rot y = y

/-- The contractible states satisfy the two conditions. -/
theorem isMap_of_contractible [Fintype G] [DecidableEq G] [CommRing R] {P : ContractionState G R}
    {η A : Rˣ} {N : ℕ} {a b : G} {S : ℤ} (h : P.Contractible η A N a b S) : IsMap P :=
  ⟨h.flip_flip, h.rot_of_flip_eq⟩

/-- The pairing keeps the darts that are not inert. -/
theorem IsMap.flip_flip_ne_iff {P : ContractionState G R} (h : IsMap P) (y : G) :
    P.flip (P.flip y) ≠ P.flip y ↔ P.flip y ≠ y := by
  rw [h.flip_flip, ne_comm]

/-- The rotation keeps the darts that are not inert. -/
theorem IsMap.flip_rot_ne_iff {P : ContractionState G R} (h : IsMap P) (y : G) :
    P.flip (P.rot y) ≠ P.rot y ↔ P.flip y ≠ y := by
  refine not_congr ⟨fun hy => ?_, fun hy => ?_⟩
  · rwa [P.rot.injective (h.rot_of_flip_eq _ hy)] at hy
  · rw [h.rot_of_flip_eq y hy, hy]

/-- The ribbon graph of the darts that are not inert, with the pairing as involution and the
reversed rotation. -/
def toRibbonGraph {G : Type} [Fintype G] [DecidableEq G] {P : ContractionState G R}
    (h : IsMap P) : CombinatorialMap where
  H := {y // P.flip y ≠ y}
  rot := (P.rot.subtypePerm h.flip_rot_ne_iff).symm
  opp := P.flip.subtypePerm h.flip_flip_ne_iff
  opp_opp y := Subtype.ext (h.flip_flip y)
  opp_ne y hy := y.2 (congrArg Subtype.val hy)

/-- **The boundary walk of a contraction state is the face permutation of its ribbon graph** on the
darts that are not inert, and it fixes the inert darts. -/
theorem facePerm_eq {G : Type} [Fintype G] [DecidableEq G] {P : ContractionState G R}
    (h : IsMap P) : P.facePerm = Perm.ofSubtype (toRibbonGraph h).facePerm := by
  ext1 y
  by_cases hy : P.flip y = y
  · refine Eq.trans ?_ (Perm.ofSubtype_apply_of_not_mem (p := fun y => P.flip y ≠ y) _
      (not_not.2 hy)).symm
    exact (congrArg P.rot hy).trans (h.rot_of_flip_eq y hy)
  · exact (Perm.ofSubtype_apply_of_mem (p := fun y => P.flip y ≠ y)
      (toRibbonGraph h).facePerm hy).symm

/-- **The face permutation of every ribbon graph is a boundary walk**: that of a contraction state
on the same darts with the same involution and the reversed rotation. -/
theorem facePerm_eq_of_ribbonGraph (Γ : CombinatorialMap) {P : ContractionState Γ.H R}
    (hr : P.rot = Γ.rot.symm) (hf : P.flip = Γ.opp) : P.facePerm = Γ.facePerm := by
  rw [ContractionState.facePerm, hr, hf]
  rfl

/-- The boundary walk is carried along by a bijection of the darts that respects the rotation and
the pairing, so `facePerm_eq` also describes it for darts in other universes. -/
theorem permCongr_facePerm (e : G ≃ G') {P : ContractionState G R} {P' : ContractionState G' R'}
    (hr : P'.rot = e.permCongr P.rot) (hf : P'.flip = e.permCongr P.flip) :
    P'.facePerm = e.permCongr P.facePerm := by
  ext1 y
  simp [ContractionState.facePerm, hr, hf, permCongr_apply]

end Published2.Links.ContractionState
