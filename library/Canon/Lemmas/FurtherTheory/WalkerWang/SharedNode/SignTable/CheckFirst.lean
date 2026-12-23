/-
The first part of the check of the sign table.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.SignTable.Configurations

/-!
# The first part of the table

The kernel runs the test of every entry in this part of the table.

## Main results

* `FurtherTheory.WalkerWang.SignTable.check_first`: these entries pass.
-/

namespace FurtherTheory.WalkerWang.SignTable

/-- The first part of the table passes its test. -/
theorem check_first : ((configurationGroups.take 6).flatten).all checkEntry = true := by
  decide +kernel

end FurtherTheory.WalkerWang.SignTable
