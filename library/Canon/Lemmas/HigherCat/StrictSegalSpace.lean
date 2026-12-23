import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.HigherCat.SegalPasting
import Canon.Lemmas.HigherCat.StrictSegalGlue

/-!
# Simplicial spaces with strict compositions

A simplicial space whose strings of arrows are determined by their arrows, such as that of a
simplicial category, is a Segal space when its objects form a Kan complex and the source of an arrow
is a Kan fibration.

## Main results

* `HigherCat.isPullback_of_isStrictSegal`
* `HigherCat.isSegalSpace_of_isPullback`
-/

universe u

open CategoryTheory Simplicial HomotopicalAlgebra
open CobordismSingularities.Pullback (isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration)
open scoped SSet.modelCategoryQuillen

namespace HigherCat

variable {X : SimplicialObject SSet.{u}}

/-- If the columns are strict Segal simplicial sets, strings are the pairs of strings that meet. -/
theorem isPullback_of_isStrictSegal (h : ∀ p, SSet.IsStrictSegal (X.flip.obj p)) (m n : ℕ) :
    IsPullback (X.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
      (X.map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) :=
  .of_forall_isPullback_app fun p => (isStrictSegal_iff_forall_isPullback _).1 (h p) m n

/-- **A simplicial space with strict compositions is a Segal space** when its objects form a Kan
complex and the source of an arrow is a Kan fibration. -/
theorem isSegalSpace_of_isPullback (h₀ : SSet.KanComplex (X _⦋0⦌))
    (h₁ : Fibration (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op))
    (h : ∀ m : ℕ, IsPullback (X.map (SimplexCategory.subinterval (n := m + 1) 0 m (by omega)).op)
      (X.map (SimplexCategory.subinterval (n := m + 1) m 1 le_rfl).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)) : IsSegalSpace X := by
  have hK (m : ℕ) : SSet.KanComplex (X _⦋m⦌) := by
    induction m with
    | zero => exact h₀
    | succ m ih =>
      have := fibration_of_isPullback (h m).flip
      exact isFibrant_of_fibration (X.map (SimplexCategory.subinterval (n := m + 1) 0 m _).op)
  exact ⟨hK, isHomotopyPullback_subinterval_of_forall_one X hK fun m =>
    .of_isWeakEquivalence_lift (h m).w
      (isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration (h m))⟩

end HigherCat
