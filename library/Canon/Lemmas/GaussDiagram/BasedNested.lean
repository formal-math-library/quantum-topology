import Canon.GaussDiagram.Based
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Fin.Basic

/-!
# Nested based Gauss diagrams

For every `n` there is a based Gauss diagram with `n` arrows, the one whose arrows are nested; so
there are infinitely many based Gauss diagrams.
-/

namespace BasedGaussDiagram

/-- The based Gauss diagram with `n` nested arrows of sign `1`: the point `i` is paired with the
point `2 * n - 1 - i`, and the heads are the last `n` points. -/
def nested (n : ℕ) : BasedGaussDiagram where
  arrows := n
  partner := Fin.rev
  isHead := fun i => decide (n ≤ i.val)
  sign := fun _ => 1
  partner_partner := Fin.rev_rev
  isHead_partner i := by
    have hi := i.isLt
    by_cases h : n ≤ i.val <;> simp [Fin.val_rev, h] <;> omega
  sign_partner _ := rfl

/-- The based Gauss diagram `nested n` has `n` arrows. -/
theorem nested_arrows (n : ℕ) : (nested n).arrows = n :=
  rfl

/-- Different numbers `n` give different based Gauss diagrams `nested n`. -/
theorem nested_injective : Function.Injective nested := fun a b h => by
  simpa only [nested_arrows] using congrArg arrows h

/-- There are infinitely many based Gauss diagrams. -/
theorem infinite : Infinite BasedGaussDiagram :=
  Infinite.of_injective nested nested_injective

end BasedGaussDiagram
