/-
The least level that reaches the column, read on the column as a filtered complex.
-/
import Canon.Lemmas.KnotFloer.HatCone.LeastLevel
import Canon.Lemmas.KnotFloer.SurgeryFormula.SwapNormalisation

/-!
# The least level of the column as a filtered complex

The column of a knot complex is the complex at `U = 0` filtered by the Alexander grading, so its
part `j ≤ m` reaches it exactly when the induced filtration of the column is non-zero at `m`.

## Main results

* `KnotFloer.HatCone.isLeast_columnPart_iff_knotColumn`
-/

noncomputable section

namespace KnotFloer.HatCone

open SurgeryFormula

/-- **The least level that reaches the column is that of the filtration induced on its
homology.** -/
theorem isLeast_columnPart_iff_knotColumn {G : Type} (C : KnotComplex G) (n : ℤ) :
    IsLeast {m | ReachesColumn C (columnPart m)} n ↔
      IsLeast {k | FilteredComplex.inducedFiltration (knotColumn C).d (knotColumn C).filtration k
        ≠ ⊥} n := by
  simp only [reachesColumn_columnPart_iff, FilteredComplex.inducedFiltration_ne_bot_iff,
    knotColumn_d]
  rfl

end KnotFloer.HatCone

end
