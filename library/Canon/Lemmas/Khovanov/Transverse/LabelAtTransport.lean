/-
Labels at points under relabellings.
-/
import Canon.Khovanov.LabelAt
import Canon.Lemmas.Khovanov.IsoHomology

/-!
# Labels at points under a relabelling

The bijection of enhanced states of a relabelling keeps the smoothings at corresponding crossings
and the labels at corresponding points, and is determined by this.

## Main results

* `KhovanovB.EnhancedState.state_isoEquiv`, `KhovanovB.EnhancedState.labelAt_isoEquiv_inl`,
  `KhovanovB.EnhancedState.labelAt_isoEquiv_inr`: the properties.
* `KhovanovB.EnhancedState.eq_isoEquiv`: they determine the image.
-/

namespace KhovanovB

open Diagram

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- The image under a relabelling has the same smoothing at a corresponding crossing. -/
theorem EnhancedState.state_isoEquiv (h : D.IsIsoVia D' e r) (S : EnhancedState D)
    (c : D.Crossing) : (EnhancedState.isoEquiv h S).state (e c) = S.state c := by
  show CubeRelabel.relabelState e S.state (e c) = S.state c
  simp

/-- The image under a relabelling has the same label at a corresponding dart. -/
theorem EnhancedState.labelAt_isoEquiv_inl (h : D.IsIsoVia D' e r) (S : EnhancedState D)
    (u : D.Dart) :
    (EnhancedState.isoEquiv h S).labelAt (.inl (e u.1, u.2 + r u.1)) = S.labelAt (.inl u) := by
  have := EnhancedState.isoEquiv_label h S (D.edgeOf u)
  rw [PD.IsIsoVia.edgeMap_edgeOf, PD.circleOf_edgeOf, PD.circleOf_edgeOf,
    PD.IsIsoVia.dartEquiv_apply] at this
  exact this

/-- The image under a relabelling has the same label at a corresponding component without
crossings. -/
theorem EnhancedState.labelAt_isoEquiv_inr (h : D.IsIsoVia D' e r) (S : EnhancedState D)
    (l : Fin D.loops) (l' : Fin D'.loops) (hl : (l' : ℕ) = l) :
    (EnhancedState.isoEquiv h S).labelAt (.inr l') = S.labelAt (.inr l) := by
  have := EnhancedState.isoEquiv_label h S (Sum.inr l)
  rw [PD.IsIsoVia.edgeMap_inr] at this
  obtain rfl : l' = Fin.cast h.loops_eq l := Fin.ext hl
  exact this

/-- The image under a relabelling is the only enhanced state with these properties. -/
theorem EnhancedState.eq_isoEquiv (h : D.IsIsoVia D' e r) (S : EnhancedState D)
    (S' : EnhancedState D') (hs : ∀ c, S'.state (e c) = S.state c)
    (hd : ∀ u : D.Dart, S'.labelAt (.inl (e u.1, u.2 + r u.1)) = S.labelAt (.inl u))
    (hl : ∀ (l : Fin D.loops) (l' : Fin D'.loops), (l' : ℕ) = l →
      S'.labelAt (.inr l') = S.labelAt (.inr l)) :
    S' = EnhancedState.isoEquiv h S := by
  have hstate : S'.state = (EnhancedState.isoEquiv h S).state := by
    funext c'
    obtain ⟨c, rfl⟩ := e.surjective c'
    rw [hs, EnhancedState.state_isoEquiv]
  have hlab : ∀ p, S'.label (D'.circleOf S'.state p) = (EnhancedState.isoEquiv h S).label
      (D'.circleOf (EnhancedState.isoEquiv h S).state p) := by
    intro p
    obtain ⟨q, rfl⟩ := h.edgeMap_surjective p
    rw [EnhancedState.isoEquiv_label]
    rcases q with q | l
    · induction q using Quotient.inductionOn with
      | h u =>
        have := hd u
        rw [← h.dartEquiv_apply] at this
        exact this
    · exact hl l (Fin.cast h.loops_eq l) rfl
  obtain ⟨t, g⟩ := S'
  generalize EnhancedState.isoEquiv h S = T at hstate hlab
  obtain ⟨t', g'⟩ := T
  simp only at hstate
  subst hstate
  refine congrArg (EnhancedState.mk t) (funext fun C => ?_)
  obtain ⟨p, rfl⟩ := D'.circleOf_surjective t C
  exact hlab p

end KhovanovB
