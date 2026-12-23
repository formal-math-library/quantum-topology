/-
Enhanced states of the mirror image: the dual states of the proofs and the official ones.
-/
import Canon.Lemmas.FloerAnalysis.BDC.MirrorRank
import Canon.Published2.MirrorState

/-!
# Dual enhanced states of the mirror image

The proofs and the official file send the enhanced states of a link diagram to those of its mirror
image by exchanging the two smoothings at every crossing and the two labels on every circle.  For
the reduced complex the proofs first relabel the marked circle, which the official notion does in
one step.

## Main results

* `Published2.Links.MirrorState.mirrorCircle_eq`: the two identifications of the circles are equal.
* `Published2.Links.MirrorState.mirrorState_eq`: the two dual states are equal.
* `Published2.Links.MirrorState.mirrorReduced_eq`: so are the two dual states of the reduced
  complex.
-/

namespace Published2.Links.MirrorState

open Diagram KhovanovB

variable {D : PD}

/-- The proofs' identification of the circles of a state with the circles of the opposite state of
the mirror image is the official one, for every state of every diagram. -/
theorem mirrorCircle_eq (s : D.State) :
    FloerAnalysis.BDC.mirrorCircle D s = Published2.MirrorState.circle D s :=
  rfl

/-- The proofs' dual of an enhanced state is the official one, for every enhanced state of every
diagram. -/
theorem mirrorState_eq (S : EnhancedState D) :
    FloerAnalysis.BDC.mirrorState S = Published2.MirrorState.dual S :=
  rfl

/-- The labels of the two duals of a state of the reduced complex: relabelling the marked circle and
then exchanging all labels has the effect of exchanging the other labels only. -/
theorem not_update_eq (p : D.Edge) (s : D.State) (l : D.Circle s → Bool)
    (C : D.mirror.Circle (Published2.MirrorState.opposite s)) :
    (!Function.update l (D.circleOf s p) true ((Published2.MirrorState.circle D s).symm C)) =
      if C = D.mirror.circleOf (Published2.MirrorState.opposite s) p then false
      else !l ((Published2.MirrorState.circle D s).symm C) := by
  have h : D.mirror.circleOf (Published2.MirrorState.opposite s) p =
      Published2.MirrorState.circle D s (D.circleOf s p) :=
    (FloerAnalysis.BDC.mirrorCircle_circleOf D s p).symm
  obtain ⟨C, rfl⟩ := (Published2.MirrorState.circle D s).surjective C
  rw [h, Equiv.symm_apply_apply, Function.update_apply]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> rfl

/-- The proofs' dual of a state of the reduced complex, which gives the marked circle the label `x`
and then dualises, is the official one, for every diagram and every marked arc. -/
theorem mirrorReduced_eq {p : D.Edge} (S : ReducedState D p) :
    FloerAnalysis.BDC.mirrorReduced p S = Published2.MirrorState.reducedDual S :=
  Subtype.ext (congrArg (EnhancedState.mk (D := D.mirror) fun c => !S.1.state c)
    (funext fun C => not_update_eq p S.1.state S.1.label C))

end Published2.Links.MirrorState
