import Canon.InfinityCat.EnvelopingAlgebra.ModuleCategory
import Canon.Lemmas.Supplements.LeftActions.Values

/-!
# Left modules among infinity-categories are the left action objects

A left action object (Lurie, *Higher algebra*, Definition 4.2.2.2) is a diagram on `N(Δᵒᵖ) × Δ¹`
with Segal's conditions.  Among infinity-categories these are exactly the diagrams of a
left-tensored infinity-category.

## Main results

* `InfinityCat.exists_isModuleCategory_iff_isLeftAction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open Supplements

namespace InfinityCat

variable {χ : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1 ⊗ Δ[1]) ⟶ CatInfty.{u}}

/-- **A diagram `χ` of infinity-categories is the left module of some left-tensored
infinity-category exactly if it is a left action object**: at the end `1` the functors from the
value at `[n]` to those at its `n` intervals are jointly an equivalence, and so are, for every `n`,
the functors from the value at `([n], 0)` to that at `([n], 1)` and, along the last vertex, to that
at `([0], 0)`. -/
theorem exists_isModuleCategory_iff_isLeftAction :
    (∃ (T M : SSet.{u}) (p : T ⟶ NDelta.{u} 1) (r : M ⟶ T), IsModuleCategory χ p r) ↔
      (∀ n : ℕ, IsEquivalence (Pi.lift fun c : DeltaN.Cell fun _ : Fin 1 => ⦋n⦌ =>
        LeftActions.functorOf χ (LeftActions.cylinderEdge (NDelta.cellEdge _ c) (le_refl 1)))) ∧
      ∀ n : ℕ, IsEquivalence (lift
        (LeftActions.functorOf χ
          (LeftActions.cylinderEdge (Edge.id (NDelta.pt fun _ => ⦋n⦌)) zero_le_one))
        (LeftActions.functorOf χ
          (LeftActions.cylinderEdge (NDelta.lastVertexEdge n) (le_refl 0)))) :=
  LeftActions.exists_isLeftTensored_iff χ

end InfinityCat
