/-
The forms with a primitive on a subset are the exact forms there.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.PrimitiveOn
import Canon.Published3.Manifold.ExactFormOn

/-!
# Forms with a primitive on a subset

## Main results

* `Published3.Links.ExactFormOn.hasPrimitiveOn_iff`: a form has a primitive on a subset exactly when
  it is exact there.
-/

open scoped Manifold ContDiff

namespace Published3.Links.ExactFormOn

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

/-- A form has a primitive on a subset exactly when it is exact there. -/
theorem hasPrimitiveOn_iff {O : Set M}
    {ν : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ} :
    Manifold.HasPrimitiveOn I O ν ↔ Published3.IsExactFormOn I O ν :=
  Iff.rfl

end Published3.Links.ExactFormOn
