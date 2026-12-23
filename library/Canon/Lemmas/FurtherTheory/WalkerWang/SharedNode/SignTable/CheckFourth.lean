/-
The fourth part of the check of the sign table.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.SignTable.Configurations

/-!
# The fourth part of the table

The kernel runs the test of every entry in this part of the table.

## Main results

* `FurtherTheory.WalkerWang.SignTable.check_fourth`: these entries pass.
-/

namespace FurtherTheory.WalkerWang.SignTable

/-- The fourth part of the table passes its test. -/
theorem check_fourth : ((configurationGroups.drop 18).flatten).all checkEntry = true := by
  decide +kernel

end FurtherTheory.WalkerWang.SignTable
