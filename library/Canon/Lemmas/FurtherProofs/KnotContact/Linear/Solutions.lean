/-
Solutions of the linearised equation of a disc with moving ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Gauged

/-!
# Solutions of the linearised equation

The velocity of a family of discs solves the linearised equation, but it need not decay at the
punctures: they may move, and the cylinders there may be translated.  So it is an admitted section
up to a combination of the variations added at the punctures.

## Main definitions

* `KnotContact.FramedTarget.IsSolution T x u r v`: the solutions.
* `KnotContact.LinkDisc.IsCylinder`: the discs whose symmetries have dependent velocities.
-/

noncomputable section

namespace KnotContact

/-- The field `v` solves the linearised equation at the map `u`, and is an admitted section up to
the variations at the punctures. -/
def FramedTarget.IsSolution (T : FramedTarget) {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase) (r : Vec)
    (v : ℂ → Vec) : Prop :=
  dbarOperator x (T.potential u) v = 0 ∧ ∃ c : Fin (k * 2) → ℝ,
    v - ∑ j, c j • T.endVariation x u j ∈ (T.problem x u r).sections

/-- The disc is the cylinder over a chord. -/
def LinkDisc.IsCylinder {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (D : LinkDisc K p J) : Prop :=
  D.arity = 1 ∧ ∀ i, D.chord i = D.top ∧ D.isPositive i = false

end KnotContact

end
