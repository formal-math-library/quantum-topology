/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Kirby.CobordismCategory.BoundaryFunctor
import Canon.Lemmas.CategoryTheory.Monoidal.TensoratorExt

/-!
# The braided structure of the front boundary functor

The front boundary of a boundary connected sum of 2-handlebodies is the boundary connected sum of
their front boundaries, and the braiding goes to the braiding.  The braided monoidal structure that
says this by identities is unique.

## Main result

* `Kirby.eq_boundaryFunctor_braided_iff`
-/

open CategoryTheory MonoidalCategory

namespace Kirby

/-- The braided monoidal structure of the front boundary functor `∂ : 4HB ⥤ 3Cob` is the only one
whose comparison maps `∂ X ⊗ ∂ Y ⟶ ∂ (X ⊗ Y)` are identities. -/
theorem eq_boundaryFunctor_braided_iff (m : boundaryFunctor.toFunctor.Braided) :
    m = boundaryFunctor_braided ↔ ∀ X Y : HandlebodyCat, m.toLaxMonoidal.μ X Y = 𝟙 _ := by
  refine ⟨?_, fun h => Functor.Braided.ext_of_μ h⟩
  rintro rfl
  exact fun _ _ => rfl

end Kirby
