import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTurn
import Canon.Published2.RibbonRow.Dual

/-!
# Rows of ends after a half turn

The half turn of a drawing reads a row of ends from right to left with the directions reversed,
`Canon.Skein.turnEnds`.  This is the official dual of a row of signed colours.
-/

namespace Published2.Links.RibbonRow

/-- For every row of coloured ends the row after the half turn is the official dual row. -/
theorem turnEnds_eq_dual {κ : Type*} (s : List (κ × Bool)) :
    Canon.Skein.turnEnds s = Published2.RibbonRow.dual s :=
  rfl

end Published2.Links.RibbonRow
