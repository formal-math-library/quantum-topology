/-
The product with a self-dual two-form is skew.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormProduct

/-!
# The product with a self-dual two-form is skew

* `FurtherProofs.InstantonKnot.inner_formProduct`: the inner product of a vector with its image.
-/

open scoped RealInnerProductSpace

namespace FurtherProofs.InstantonKnot

/-- The product with a self-dual two-form is skew. -/
theorem inner_formProduct {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w : PiLp 2 fun _ : Fin 4 => ℝ} (hw : w 0 = 0) (a b : PiLp 2 fun _ : Fin 4 => V) :
    ⟪formProduct V w a, b⟫ = -⟪a, formProduct V w b⟫ := by
  simp only [PiLp.inner_apply, formProduct_apply, productMatrix, Fin.sum_univ_four, hw]
  simp [symbolMatrix, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

end FurtherProofs.InstantonKnot
