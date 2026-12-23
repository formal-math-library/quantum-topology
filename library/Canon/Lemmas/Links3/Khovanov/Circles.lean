/-
The diagram of disjoint circles and its enhanced states.
-/
import Canon.Khovanov.Basic

/-!
# Disjoint circles and their enhanced states

The diagram of `k` disjoint circles has no crossing and one smoothing, and its enhanced states are
the labellings of the circles.  They serve as examples in the tests.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

/-- The diagram of `k` disjoint circles without crossings. -/
def circles (k : ℕ) : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    fun c => c.elim0, k⟩

/-- The enhanced state of `k` disjoint circles in which the circle `i` has the label `l i`, where
`true` stands for `x` and `false` for `1`. -/
def labels {k : ℕ} (l : Fin k → Bool) : EnhancedState (circles k) :=
  ⟨fun c => c.elim0, Sum.elim (fun d => d.1.1.elim0) l⟩

/-- One of the circles, as an arc of the diagram. -/
def circleArc {k : ℕ} (i : Fin k) : (circles k).Edge :=
  Sum.inr i

end Published3.Khovanov
