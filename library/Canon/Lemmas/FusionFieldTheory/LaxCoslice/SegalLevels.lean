import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HomotopyPullback

/-!
# Maps of Segal spaces which are weak equivalences on objects and arrows

## Main results

* `FusionFieldTheory.isWeakEquivalence_app_of_isSegalSpace`: such a map is a weak equivalence at
  every level.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace FusionFieldTheory

/-- A map of Segal spaces which is a weak equivalence on objects and on arrows is a weak
equivalence at every level. -/
theorem isWeakEquivalence_app_of_isSegalSpace {X Y : SimplicialObject SSet.{u}} (φ : X ⟶ Y)
    (hX : IsSegalSpace X) (hY : IsSegalSpace Y) (h₀ : IsWeakEquivalence (φ.app (op ⦋0⦌)))
    (h₁ : IsWeakEquivalence (φ.app (op ⦋1⦌))) :
    ∀ n : ℕ, IsWeakEquivalence (φ.app (op ⦋n⦌))
  | 0 => h₀
  | n + 1 => by
    have ih := isWeakEquivalence_app_of_isSegalSpace φ hX hY h₀ h₁ n
    have := hX.1 0; have := hX.1 1; have := hX.1 n
    have := hY.1 0; have := hY.1 1; have := hY.1 n
    have hx := (hX.2 n 1).isWeakEquivalence_lift
    have hy := (hY.2 n 1).isWeakEquivalence_lift
    have hM := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence ih h₁ h₀
      (f := X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op)
      (g := X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (f' := Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op)
      (g' := Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (φ.naturality _) (φ.naturality _)
    refine IsWeakEquivalence.of_comp_right hy ?_
    have e : φ.app (op ⦋n + 1⦌) ≫ hoPullback.lift (hY.2 n 1).w =
        hoPullback.lift (hX.2 n 1).w ≫ hoPullback.map (φ.app (op ⦋n⦌)) (φ.app (op ⦋1⦌))
          (φ.app (op ⦋0⦌)) (φ.naturality _) (φ.naturality _) := by
      rw [hoPullback.comp_lift, hoPullback.lift_map]
      exact hoPullback.lift_congr _ (φ.naturality _).symm (φ.naturality _).symm
    exact e ▸ hx.comp hM

end FusionFieldTheory
