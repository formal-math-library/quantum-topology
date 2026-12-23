/-
The index of operators which split in the limit.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# The index of operators that split

Let operators on manifolds with longer and longer necks split in the limit into an operator on the
pieces.  If the latter is a Fredholm operator, then the former are so in the end, with the same
index.

## Main result

* `FurtherProofs.InstantonKnot.IsExhausting.eventually_isFredholm_index_eq`: the theorem.
-/

open ContinuousLinearMap (IsFredholm)

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)] {E' F' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [CompleteSpace F'] {P : ∀ i, Pieces (E i) (F i) E' F'} {T : ∀ i, E i →L[ℝ] F i} {S : E' →L[ℝ] F'}

/-- **Operators which split in the limit** have in the end the index of the operator on the
pieces. -/
theorem IsExhausting.eventually_isFredholm_index_eq (hP : IsExhausting l P)
    (hT : IsSplitting l P T S) (hS : IsFredholm S) :
    ∀ᶠ i in l, IsFredholm (T i) ∧ (T i).toLinearMap.index = S.toLinearMap.index := by
  obtain ⟨p, q, S', rfl, h⟩ := exists_corner_eq hS
  have h1 : HasCompactBorder S' := ⟨mem_approximable_of_finiteDimensional _ (.inl inferInstance),
    mem_approximable_of_finiteDimensional _ (.inr inferInstance)⟩
  filter_upwards [hP.extend.eventually_isInvertible (hP.isSplitting_glued hT h1) h] with i hi
  have h2 : corner ((P i).glued (T i) S') = T i := by
    ext x
    simp [corner_apply, Pieces.glued_apply, ← Prod.zero_eq_mk]
  have h3 := isFredholm_of_prod hi
  rw [← corner, h2] at h3
  exact ⟨h3.1, h3.2.trans (isFredholm_of_prod h).2.symm⟩

end FurtherProofs.InstantonKnot
