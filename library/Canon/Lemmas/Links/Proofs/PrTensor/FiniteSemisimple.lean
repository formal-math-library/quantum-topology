/-
Ind-completions of finite semisimple categories: by simple objects and as an ind-completion.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimple
import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimpleOfInd

/-!
# Ind-completions of finite semisimple categories

`PrTensor.IsFiniteSemisimple k M` asks that `M` be the ind-completion of a finite semisimple
`k`-linear category. `Canon.IsIndFiniteSemisimple k M` is a property of an abelian category `M`
itself: it has small coproducts and finitely many simple objects up to isomorphism, these are
compact with finite-dimensional spaces of morphisms, and each object is a coproduct of simple
objects. The two agree on abelian categories, and a linear category with the first property is
abelian.

## Main results

* `Published.Links.FiniteSemisimple.isIndFiniteSemisimple_iff`: the two agree for abelian `M`.
* `Published.Links.FiniteSemisimple.isFiniteSemisimple_iff_exists`: the first in terms of the second
  for all linear `M`.
-/

universe u

namespace Published.Links.FiniteSemisimple

open CategoryTheory

/-- A linear category is finite semisimple in the sense of `PrTensor.IsFiniteSemisimple` exactly
when it is abelian and has the property `Canon.IsIndFiniteSemisimple`. -/
theorem isFiniteSemisimple_iff_exists (k : Type u) [Field k] (M : Type (u + 1)) [Category.{u} M]
    [Preadditive M] [Linear k M] :
    PrTensor.IsFiniteSemisimple k M ↔
      ∃ h : Canon.IsAbelianCategory M, letI := h.abelian; Canon.IsIndFiniteSemisimple k M :=
  ⟨BraidedDualizability.Closure.exists_isIndFiniteSemisimple,
    BraidedDualizability.Closure.isFiniteSemisimple_of_ind⟩

/-- For an abelian linear category `Canon.IsIndFiniteSemisimple` and `PrTensor.IsFiniteSemisimple`
agree. -/
theorem isIndFiniteSemisimple_iff (k : Type u) [Field k] (M : Type (u + 1)) [Category.{u} M]
    [Abelian M] [Linear k M] :
    Canon.IsIndFiniteSemisimple k M ↔ PrTensor.IsFiniteSemisimple k M := by
  have hM : Canon.IsAbelianCategory M :=
    { hasFiniteProducts := inferInstance
      hasKernels := inferInstance
      hasCokernels := inferInstance }
  exact ⟨fun h => (isFiniteSemisimple_iff_exists k M).2 ⟨hM, h⟩,
    fun h => ((isFiniteSemisimple_iff_exists k M).1 h).elim fun _ h => h⟩

end Published.Links.FiniteSemisimple
