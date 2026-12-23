import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction

/-!
# Equivalences keep and reflect terminal objects

## Main results

* `InfinityCat.IsEquivalence.isHomTerminal_app_iff`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- An object is terminal exactly when its image under an equivalence is. -/
theorem IsEquivalence.isHomTerminal_app_iff {F : X ⟶ Y} (hF : IsEquivalence F) (z : X _⦋0⦌) :
    IsHomTerminal Y (F.app _ z) ↔ IsHomTerminal X z := by
  have := hF.1
  have := hF.2.1
  rw [← isStronglyFinal_iff_isHomTerminal, ← isStronglyFinal_iff_isHomTerminal,
    isStronglyFinal_iff_isStronglyInitial_op, isStronglyFinal_iff_isStronglyInitial_op]
  exact ⟨hF.op.isStronglyInitial_of_app, hF.op.isStronglyInitial_app⟩

end InfinityCat
