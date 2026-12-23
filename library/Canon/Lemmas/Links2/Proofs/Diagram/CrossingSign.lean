/-
Positive crossings of oriented codes and the local writhe.
-/
import Canon.Bridge.Proofs.Diagram.OrientedCode

/-!
# Positive crossings and the local writhe

The proofs record the sign of a crossing of an oriented diagram as a truth value,
`Diagram.PD.isPositiveAt`; officially it is the local writhe `Diagram.PD.sign`, an integer.

## Main results

* `isPositiveAt_eq_true_iff`, `isPositiveAt_eq_false_iff`: the truth value is `true` exactly at
  the crossings with local writhe `1`, and `false` exactly at those with local writhe `-1`.
-/

namespace Published2.Links.CrossingSign

variable (D : Diagram.PD) (o : D.Orientation) (c : D.Crossing)

/-- A crossing of an oriented diagram counts as positive exactly when its local writhe is `1`. -/
theorem isPositiveAt_eq_true_iff : D.isPositiveAt o c = true ↔ D.sign o c = 1 := by
  rw [D.sign_eq_ite_isPositiveAt]
  cases D.isPositiveAt o c <;> simp

/-- A crossing of an oriented diagram counts as not positive exactly when its local writhe is
`-1`. -/
theorem isPositiveAt_eq_false_iff : D.isPositiveAt o c = false ↔ D.sign o c = -1 := by
  rw [D.sign_eq_ite_isPositiveAt]
  cases D.isPositiveAt o c <;> simp

end Published2.Links.CrossingSign
