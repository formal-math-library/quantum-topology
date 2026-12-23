/-
The empty web has an integral splitting.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebZero
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplitting

/-!
# The splitting of the empty web

The empty web has one colouring and the empty foam pairs to one with itself.

* `GlFoam.hasIntegralSplitting_empty`: its splitting.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween Witness

/-- The empty web has an integral splitting: the empty foam, both ways. -/
theorem hasIntegralSplitting_empty (N : ℕ) : HasIntegralSplitting N PlaneWeb.empty := by
  classical
  have hh : emptyBetween.toDecoratedFoam.IsHomogeneous := by rintro ⟨t⟩; exact t.elim0
  refine ⟨1, fun _ => 0, Matrix.of fun γ _ => colourCovector N emptyBetween γ.1,
    Matrix.of fun _ γ => colourVector N emptyBetween γ.1, fun _ => ?_, fun _ => ?_, ?_⟩
  · rw [neg_zero]
    exact degree_emptyBetween N ▸ colourCovector_mem_columnPart hh
  · exact degree_emptyBetween N ▸ colourVector_mem_rowPart hh
  have : IsEmpty (Fin PlaneWeb.empty.numEdges) := Fin.isEmpty
  ext γ γ'
  obtain rfl : γ' = γ := Subsingleton.elim _ _
  have h := algebraMap_polynomialValue_int (N := N) emptyBetween emptyBetween
  rw [polynomialValue_emptyBetween_stack, map_one, ← sum_colourings_colourVector_mul,
    Fintype.sum_subsingleton _ γ'] at h
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.of_apply,
    mul_comm]
  exact h.symm

end GlFoam
