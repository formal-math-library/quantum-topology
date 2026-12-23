import Canon.HigherFusion.Condensation.Completeness

/-!
# Condensation completeness from splitting over all models

If the homs are condensation complete and every monad splits over every free model of the walking
condensation, the category is condensation complete.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat

namespace HigherFusion

variable {n : ℕ}

/-- Splitting over every free model of the walking condensation gives condensation completeness. -/
theorem isCondensationComplete_succ_of_models {C : NUpleSimplicialSpace.{u} (n + 1)}
    (hloc : IsLocallyCondensationComplete C)
    (h : ∀ (R : NUpleSimplicialSpace.{u} (n + 1))
      (i : condensationPresentation.{u} (n + 1) ⟶ R),
      IsFreeOn i → ∀ φ : (coherentNat (modelMonad i) C) _⦋0⦌, SplitsIn i φ) :
    IsCondensationComplete C :=
  ⟨hloc, h _ _ (isFreeOn_condensationShapeUnit _)⟩

end HigherFusion
