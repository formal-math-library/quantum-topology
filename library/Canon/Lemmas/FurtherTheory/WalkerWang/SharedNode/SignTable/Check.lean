/-
The check of the sign table.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.SignTable.CheckFirst
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.SignTable.CheckSecond
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.SignTable.CheckThird
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.SignTable.CheckFourth

/-!
# The table passes

All entries of the table pass their test.

## Main results

* `FurtherTheory.WalkerWang.SignTable.checkEntry_of_mem`: every entry passes.
-/

namespace FurtherTheory.WalkerWang.SignTable

/-- **Every entry of the table passes its test.** -/
theorem checkEntry_of_mem {e : ℕ × ℕ × List ℕ} (he : e ∈ configurations) : checkEntry e = true := by
  obtain ⟨g, hg, heg⟩ := List.mem_flatten.1 he
  rw [← List.take_append_drop 6 configurationGroups, List.mem_append] at hg
  rcases hg with hg | hg
  · exact List.all_eq_true.1 check_first e (List.mem_flatten.2 ⟨g, hg, heg⟩)
  rw [← List.take_append_drop 6 (configurationGroups.drop 6), List.mem_append, List.drop_drop] at hg
  rcases hg with hg | hg
  · exact List.all_eq_true.1 check_second e (List.mem_flatten.2 ⟨g, hg, heg⟩)
  rw [← List.take_append_drop 6 (configurationGroups.drop (6 + 6)), List.mem_append,
    List.drop_drop] at hg
  rcases hg with hg | hg
  · exact List.all_eq_true.1 check_third e (List.mem_flatten.2 ⟨g, hg, heg⟩)
  · exact List.all_eq_true.1 check_fourth e (List.mem_flatten.2 ⟨g, hg, heg⟩)

end FurtherTheory.WalkerWang.SignTable
