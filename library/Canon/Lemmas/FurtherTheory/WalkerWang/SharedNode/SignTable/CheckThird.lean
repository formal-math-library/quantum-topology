/-
The third part of the check of the sign table.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.SignTable.Configurations

/-!
# The third part of the table

The kernel runs the test of every entry in this part of the table.

## Main results

* `FurtherTheory.WalkerWang.SignTable.check_third`: these entries pass.
-/

namespace FurtherTheory.WalkerWang.SignTable

/-- The third part of the table passes its test. -/
theorem check_third : (((configurationGroups.drop 12).take 6).flatten).all checkEntry = true := by
  decide +kernel

end FurtherTheory.WalkerWang.SignTable
