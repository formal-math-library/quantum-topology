import Canon.Lemmas.InfinityCat.BarConeCategories
import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram
import Canon.Lemmas.InfinityCat.DeltaCut

/-!
# The n-fold simplex category in a larger universe

The nerve of the opposite of `Δⁿ`, with its cut functor and the edges of its cells, does not depend
on the universe.

## Main definition

* `InfinityCat.NDelta.uliftIso n`
-/

universe w u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

namespace NDelta

/-- The nerve of the opposite of `Δⁿ` in a larger universe. -/
def uliftIso (n : ℕ) : SSet.uliftFunctor.{w, u}.obj (NDelta.{u} n) ≅ NDelta.{max u w} n :=
  NatIso.ofComponents fun _ =>
    { hom := ↾fun x => ((x.down : ComposableArrows (DeltaN.{u} n)ᵒᵖ _) ⋙
        DeltaN.changeUniverse n : ComposableArrows (DeltaN.{max u w} n)ᵒᵖ _)
      inv := ↾fun c => ⟨c ⋙ DeltaN.changeUniverse n⟩ }

/-- The cut functor does not depend on the universe. -/
theorem uliftIso_inv_comp_cut (n : ℕ) : (uliftIso.{u + 1, u} n).inv ≫
    SSet.uliftFunctor.{u + 1, u}.map (cut n) ≫ NFin.ofULift = cut n := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The edges of cells do not depend on the universe. -/
theorem uliftIso_inv_app_cellEdge {n : ℕ} (I : Fin n → SimplexCategory) (c : DeltaN.Cell I) :
    (uliftIso.{u + 1, u} n).inv.app _ (cellEdge I c).edge = ⟨(cellEdge I c).edge⟩ := by
  refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end NDelta

end InfinityCat
