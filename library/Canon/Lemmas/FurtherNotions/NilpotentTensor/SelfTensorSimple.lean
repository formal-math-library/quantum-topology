import Canon.Lemmas.FurtherNotions.NilpotentTensor.SelfTensor
import Canon.Lemmas.FurtherNotions.UpperCentral.Nilpotent

/-!
# An obstruction to nilpotency

A semisimple nilpotent tensor category has no simple object `V`, other than the unit object, that is
a direct summand of `V ⊗ V`.

## Main results

* `FurtherNotions.not_hasSelfTensorSimple_of_isNilpotent`
-/

open CategoryTheory TensorCat

universe w v u

namespace FurtherNotions

/-- A semisimple nilpotent category has no object `V ≠ 0` whose endomorphisms are the scalars, with
no non-zero morphism to the unit object and a non-zero morphism to `V ⊗ V`. -/
theorem not_hasSelfTensorSimple_of_isNilpotent {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsSemisimple C]
    (h : TensorCat.IsNilpotent k C) : ¬ HasSelfTensorSimple k C := by
  have := h.1
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  exact fun hV => not_isUpperCentralNilpotent_of_hasSelfTensorSimple k hV
    ((isNilpotent_iff_isUpperCentralNilpotent k C).1 h)

end FurtherNotions
