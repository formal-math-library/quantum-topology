import Canon.Lemmas.Khovanov.Torsion.Mirror
import Canon.Published3.Khovanov.MirrorState

/-!
# The passage of enhanced states to the mirror image

The map of the enhanced states of a link diagram to those of its mirror image, which reverses all
smoothings and all labels, is the bijection `Published3.Khovanov.mirrorState`.
-/

namespace Published3.Links.KhovanovMirrorState

open Diagram KhovanovB

variable {D : PD}

/-- The label of the mirrored state on a circle is opposite to the label of the state on the same
circle. -/
theorem label_mirrorCircle (x : EnhancedState D) (C : D.Circle x.state) :
    (KhovanovB.mirrorState x).label (Published3.Khovanov.mirrorCircle D x.state C) =
      !x.label C := by
  rcases C with d | l
  · exact congrArg (fun C => !x.label C)
      (congrArg Sum.inl (Subtype.ext ((D.circleRoot_eq_self_iff x.state d.1).2 d.2)))
  · rfl

/-- The two maps of the enhanced states are equal. -/
theorem mirrorState_eq (x : EnhancedState D) :
    KhovanovB.mirrorState x = Published3.Khovanov.mirrorState D x := by
  have h : (KhovanovB.mirrorState x).label = (Published3.Khovanov.mirrorState D x).label := by
    funext C
    obtain ⟨C, rfl⟩ := (Published3.Khovanov.mirrorCircle D x.state).surjective C
    refine (label_mirrorCircle x C).trans ?_
    exact congrArg (fun C => !x.label C) (Equiv.symm_apply_apply _ C).symm
  exact congrArg (EnhancedState.mk (D := D.mirror) fun c => !x.state c) h

end Published3.Links.KhovanovMirrorState
