/-
Confined and deconfined Walker–Wang models.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.BulkStrings
import Canon.Lemmas.FurtherTheorems.WalkerWang.ClosedLattice
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathViolation
import Canon.Lemmas.FurtherTheorems.WalkerWang.RimGroundState
import Canon.Lemmas.FurtherTheorems.WalkerWang.RimPath

/-!
# Confined and deconfined Walker–Wang models

## Main results

* `FurtherTheorems.WalkerWang.isBulkConfined_of_isNondegenerate`: the model of a modular category is
  confined in the bulk.
* `FurtherTheorems.WalkerWang.not_isBulkConfined`: a model with a transparent label is not.
-/

open LatticeConjectures FurtherNotions.BoundaryStrings

namespace FurtherTheorems.WalkerWang

variable {M : Type} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}

/-- The model of a modular category is confined in the bulk. -/
theorem isBulkConfined_of_isNondegenerate (hB : B.IsNondegenerate) : IsBulkConfined T B := by
  unfold IsBulkConfined
  exact fun hL C _ _ hs _ hΩ _ hp => C.plaquetteOp_op_eq_zero hL.once hB hs hΩ hp

/-- If a label other than the unit is transparent, then the model is not confined in the bulk: on a
disc with a long rim, a string with this label round the rim commutes with the two-cells that it
threads. -/
theorem not_isBulkConfined {s : M} (hs : s ≠ T.one) (hs' : IsTransparent B s) :
    ¬ IsBulkConfined T B := by
  intro h
  have once := fun p x hx y hy (_ : x.2.1 = false) (_ : y.2.1 = false) he =>
    Rim.eq_of_edge_eq (n := 1 + 1) p (x := x) (y := y) hx hy he
  obtain ⟨hL⟩ := nonempty_latticeIn (Rim.isCellulation_cells (n := 1 + 1)) once
  obtain ⟨Ω, hΩ, h0⟩ := Rim.exists_mem_groundSpace_ne_zero (1 + 1) T B (Rim.branching (1 + 1))
  have hp := Rim.some_mem_threaded (l := 1) (m := 0) one_pos
  obtain ⟨hp₁, hp₂, -⟩ := ((Rim.bulkPath 1).mem_threaded _).1 hp
  have h₁ := ((Rim.bulkPath 1).plaquetteOp_op_eq_self once hs' hΩ hp₁ hp₂).symm.trans
    (h hL (Rim.bulkPath 1) (Rim.branching (1 + 1)) s hs Ω hΩ _ hp)
  refine ((Rim.bulkPath 1).vertexProj_op_ne_of_ne hL.hasPassage once (Rim.ends_path 1).1
    (Rim.ends_path 1).2 hs hΩ h0).1 ?_
  rw [h₁, map_zero]

end FurtherTheorems.WalkerWang
