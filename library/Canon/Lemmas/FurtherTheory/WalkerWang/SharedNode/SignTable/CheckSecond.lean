/-
The second part of the check of the sign table.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.SignTable.Configurations

/-!
# The second part of the table

The kernel runs the test of every entry in this part of the table.

## Main results

* `FurtherTheory.WalkerWang.SignTable.check_second`: these entries pass.
-/

namespace FurtherTheory.WalkerWang.SignTable

/-- The second part of the table passes its test. -/
theorem check_second : (((configurationGroups.drop 6).take 6).flatten).all checkEntry = true := by
  decide +kernel

end FurtherTheory.WalkerWang.SignTable
