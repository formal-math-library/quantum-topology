/-
Directions of velocities of discs, given by the signs of their linearised equations.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.EndMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Solutions

/-!
# The rule for directions

The space of discs with one parameter modulo symmetries is oriented by the linearised equations of
the discs: the direction of a velocity is the sign of the equation, oriented by the velocities of the
symmetries followed by this one.

## Main definition

* `KnotContact.FramedTarget.IsDirectionRule`: the rules that give these directions.
-/

noncomputable section

namespace KnotContact

/-- Discs for the target `T` with boundary on `L`, with the cylinders `c` and `e i` at their ends, have
the fields `F x u` of symmetries, and the operators `top` and `E i` are those of their ends.  The rule
`κ` gives a velocity the sign of the linearised equation, oriented by the symmetries followed by the
velocity. -/
def FramedTarget.IsDirectionRule (T : FramedTarget) (L : Set Phase) (c : ℂ → Phase) {k : ℕ}
    (e : Fin k → ℂ → Phase) (r : Vec) {n : ℕ}
    (F : (Fin k → ℝ) → (ℂ → Phase) → Fin n → ℂ → Vec) (top : EndOperator)
    (E : Fin k → EndOperator) (κ : HalfMap → (UpperHalfPlane → Phase) → ℤ) : Prop :=
  ∀ (x : Fin k → ℝ) (u V : ℂ → Phase) (h : IsDisc L T.acs x u c e) (σ : ℤˣ),
    T.IsSolution x u r (T.field x u V) →
      T.HasSign x u r (Fin.snoc (α := fun _ => ℂ → Vec) (F x u) (T.field x u V)) top E σ →
        κ h.halfMap (fun z => V z) = σ

end KnotContact

end
