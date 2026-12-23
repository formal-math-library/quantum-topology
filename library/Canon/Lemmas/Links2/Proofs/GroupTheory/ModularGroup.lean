/-
The relators of the modular group in the proofs and in the official presentation.
-/
import Canon.Lemmas.GroupTheory.ModularGroupPresentation
import Canon.Published2.ModularGroup.Presentation

/-!
# The relators of the modular group

The two relators of `SL(2, ℤ)` on two transvections which the proofs use are those of the official
presentation.
-/

namespace Published2.Links.GroupTheory.ModularGroup

/-- The relators `a b a (b a b)⁻¹` and `(a b) ^ 6` of the proofs are the official ones. -/
theorem transvectionRelators_eq :
    Matrix.SpecialLinearGroup.transvectionRelators =
      Published2.ModularGroup.transvectionRelators := rfl

end Published2.Links.GroupTheory.ModularGroup
