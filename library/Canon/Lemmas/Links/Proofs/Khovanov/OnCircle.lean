import Canon.Diagram.Circle
import Canon.Lemmas.KhovanovR3.Triangle

/-!
# The circles of a state of a link diagram

Smoothing the crossings of a diagram as a state prescribes gives disjoint circles. In the proof of
the third Reidemeister move two darts of the diagram lie on one circle when they are related by
`KhovanovR3.OnCircle`. The circles themselves form the type `Diagram.PD.Circle`, and
`Diagram.PD.dartCircle` is the circle through a dart.

## Main results

* `Published.Links.OnCircle.onCircle_iff`: two darts are related by `KhovanovR3.OnCircle`
  exactly when the circles through them are equal.
* `Published.Links.OnCircle.circleEquiv`: the circles are the classes of darts for
  `KhovanovR3.OnCircle` and the components of the diagram without crossings.
-/

noncomputable section

open Diagram

namespace Published.Links.OnCircle

variable (D : PD) (s : D.State)

/-- **Two darts lie on one circle of a state.** The relation `KhovanovR3.OnCircle` holds between two
darts exactly when their circles `Diagram.PD.dartCircle`, of type `Diagram.PD.Circle`, are equal. -/
theorem onCircle_iff (u v : D.Dart) :
    KhovanovR3.OnCircle D s u v ↔ D.dartCircle s u = D.dartCircle s v :=
  (D.dartCircle_eq_iff_circleSetoid s u v).symm

/-- The circles `Diagram.PD.Circle` of a state are the classes of darts for the relation
`KhovanovR3.OnCircle` together with the components of the diagram that meet no crossing. -/
def circleEquiv : Quot (KhovanovR3.OnCircle D s) ⊕ Fin D.loops ≃ D.Circle s :=
  Equiv.ofBijective (Sum.elim
    (Quot.lift (D.dartCircle s) fun u v => (onCircle_iff D s u v).1) (D.loopCircle s)) <| by
    constructor
    · rintro (x | i) (y | j) h
      · induction x using Quot.ind with | mk u => ?_
        induction y using Quot.ind with | mk v => ?_
        exact congrArg Sum.inl (Quot.sound ((onCircle_iff D s u v).2 h))
      · induction x using Quot.ind with | mk u => ?_
        exact absurd h (D.dartCircle_ne_loopCircle s u j)
      · induction y using Quot.ind with | mk v => ?_
        exact absurd h.symm (D.dartCircle_ne_loopCircle s v i)
      · exact congrArg Sum.inr (D.loopCircle_injective s h)
    · intro C
      obtain ⟨d, rfl⟩ | ⟨l, rfl⟩ := D.exists_eq_dartCircle_or_eq_loopCircle s C
      · exact ⟨Sum.inl (Quot.mk _ d), rfl⟩
      · exact ⟨Sum.inr l, rfl⟩

/-- The class of a dart is the circle through it. -/
theorem circleEquiv_inl (d : D.Dart) :
    circleEquiv D s (Sum.inl (Quot.mk _ d)) = D.dartCircle s d :=
  rfl

end Published.Links.OnCircle
