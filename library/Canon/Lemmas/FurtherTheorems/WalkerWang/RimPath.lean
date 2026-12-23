/-
A string round the rim of a disc as a path in the bulk.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.RimString
import Canon.FurtherTheorems.WalkerWang

/-!
# A path in the bulk round the rim

The string of `Canon.Lemmas.FurtherTheorems.WalkerWang.RimString` as a path in the bulk.

## Main definitions

* `FurtherTheorems.WalkerWang.Rim.bulkPath`: the path of a string through `l + 1` squares.

## Main results

* `FurtherTheorems.WalkerWang.Rim.some_mem_threaded`: it threads all squares but the last one.
* `FurtherTheorems.WalkerWang.Rim.ends_path`: it leads from one vertex to another.
-/

namespace FurtherTheorems.WalkerWang.Rim

/-- The string that winds round the rim, as a path in the bulk. -/
def bulkPath (l : ℕ) : BulkPath (cells (l + 1)) (cellsAndGuide (l + 1)) Sum.inl where
  __ := path l
  sourceCells := {p | (path l).source ∈ (cells (l + 1)).plaquetteVertices p}
  targetCells := {p | (path l).target ∈ (cells (l + 1)).plaquetteVertices p}
  threaded := {p | ((path l).source ∉ (cells (l + 1)).plaquetteVertices p ∧
    (path l).target ∉ (cells (l + 1)).plaquetteVertices p) ∧ ∃! w, StepsOver (path l) w ∧
      (w ∈ (cellsAndGuide (l + 1)).loop (Sum.inl p) ∨
        (cellsAndGuide (l + 1)).chord w ∈ (cellsAndGuide (l + 1)).loop (Sum.inl p))}
  isSubsystem := ⟨_, isSubsystem_cells⟩
  isGuided _ := notMem_loop_of_mem_path
  mem_sourceCells _ := Iff.rfl
  mem_targetCells _ := Iff.rfl
  mem_threaded _ := and_assoc

/-- The string threads the squares between its ends. -/
theorem some_mem_threaded {l m : ℕ} (hm : m < l) :
    some (m : ZMod (l + 1 + 3)) ∈ (bulkPath l).threaded := by
  obtain ⟨h, h'⟩ := existsUnique_step hm
  refine ⟨h, (existsUnique_congr fun w => and_congr_left' ?_).2 h'⟩
  exact steps_path

/-- The string leads from one vertex of the rim to another. -/
theorem ends_path (l : ℕ) :
    (path l).stop ≠ (path l).start ∧ (path l).source ≠ (path l).target := by
  constructor <;> intro h
  · have h : ((3 * (l + 1) / 3 : ℕ) : ZMod (l + 1 + 3)) = (0 / 3 : ℕ) := congrArg (fun x => x.1.1) h
    have := natCast_injOn (by omega) (by omega) h
    omega
  · have h : (-1 : ZMod (l + 1 + 3)) = (l + 1 : ℕ) := congrArg Prod.fst h
    have h : ((l + 2 : ℕ) : ZMod (l + 1 + 3)) = (0 : ℕ) := by
      rw [Nat.cast_succ, ← h, neg_add_cancel, Nat.cast_zero]
    exact absurd (natCast_injOn (by omega) (by omega) h) (Nat.succ_ne_zero _)

end FurtherTheorems.WalkerWang.Rim
