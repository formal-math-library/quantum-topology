import Canon.Lemmas.Hecke.Seminormal.Branching
import Canon.Published3.Hecke.Branching

/-!
# The branching rule for the Specht modules

The proofs give a standard tableau by the sequence of its cells in the order of their numbers. In
these terms the isomorphism of their branching rule is the official one.

## Main result

* `Published3.Links.HeckeBranching.branch_eq`
-/

namespace Published3.Links.HeckeBranching

open HeckeAlgebraB.Seminormal StandardTableau

universe u

variable {k : Type u} [Field k] {q : k} {m : ℕ} {ν : YD (m + 1)}
  (μ : HeckeAlgebraB.Seminormal.Sub ν)

/-- The extensions of a standard tableau by one cell agree. -/
theorem equivStd_extend (s : StandardYoungTableau μ.1.1)
    (hc : μ.1.1.cells.card + 1 = ν.1.cells.card) :
    equivStd ν.2 (StandardTableau.extend s μ.2 hc) =
      HeckeAlgebraB.Seminormal.extend μ (equivStd μ.1.2 s) := by
  refine Subtype.ext (funext fun i => (eq_cell ν.2 _ i
    ((HeckeAlgebraB.Seminormal.extend μ (equivStd μ.1.2 s)).2.mem i) ?_).symm)
  rw [extend_entry]
  induction i using Fin.lastCases with
  | last =>
    rw [if_neg fun h => extend_last_notMem μ _ ((YoungDiagram.mem_cells _).2 h),
      if_pos ((YoungDiagram.mem_cells _).1 ((HeckeAlgebraB.Seminormal.extend μ _).2.mem _))]
    exact ν.2
  | cast i =>
    rw [extend_castSucc]
    exact (if_pos (cell_mem μ.1.2 s i)).trans (entry_cell μ.1.2 s i)

/-- **The branching rule** of the proofs is the official one. -/
theorem branch_eq (hq : IsGeneric q) (f : StandardYoungTableau ν.1 →₀ k) :
    Specht.branch hq ν (Finsupp.domLCongr (R := k) (equivStd ν.2) f) μ =
      Finsupp.domLCongr (R := k) (equivStd μ.1.2)
        (Hecke.branching k ν.2 f ⟨μ.1.1, μ.1.2, μ.2⟩) := by
  refine Finsupp.ext fun t => ?_
  obtain ⟨s, rfl⟩ := (equivStd μ.1.2).surjective t
  have hc : μ.1.1.cells.card + 1 = ν.1.cells.card := (congrArg (· + 1) μ.1.2).trans ν.2.symm
  refine (Specht.branch_apply hq ν _ μ _).trans ?_
  rw [← equivStd_extend μ s hc]
  exact (congrArg f ((equivStd ν.2).symm_apply_apply _)).trans (congrArg
    (Hecke.branching k ν.2 f ⟨μ.1.1, μ.1.2, μ.2⟩) ((equivStd μ.1.2).symm_apply_apply s)).symm

end Published3.Links.HeckeBranching
