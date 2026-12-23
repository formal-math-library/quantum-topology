import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Homotopies between maps of nerves from chains of natural transformations

A chain of `n` natural transformations between functors `A ⥤ B` gives a map
`N A × Δ[n] ⟶ N B`.  Its restriction to a vertex is the nerve of the functor there.

## Main definitions and results

* `InfinityCat.chainHomotopy`, with `InfinityCat.chainHomotopy_vertex`.
-/

universe w v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace InfinityCat

variable {A B : Type w} [Category.{v} A] [Category.{v} B] {n : ℕ}

/-- The map of nerves of a chain of natural transformations. -/
def chainHomotopy (c : ComposableArrows (A ⥤ B) n) :
    (nerve A ⊗ Δ[n] : SSet.{max w v}) ⟶ nerve B where
  app d := ↾fun x =>
    let y : ComposableArrows A d.unop.len := x.1
    let i : Fin (d.unop.len + 1) →o Fin (n + 1) := SSet.stdSimplex.asOrderHom x.2
    ((i.monotone.functor ⋙ c).prod' y) ⋙ Functor.uncurry.obj (𝟭 _)
  naturality _ _ _ := rfl

/-- The restriction of the map of a chain to a vertex is the nerve of the functor there. -/
theorem chainHomotopy_vertex (c : ComposableArrows (A ⥤ B) n) (i : Fin (n + 1)) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ chainHomotopy c =
      nerveMap (c.obj i) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  let y' : ComposableArrows A d.unop.len := y
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (c.map (𝟙 i)).app (y'.obj a) ≫ (c.obj i).map (y'.map f) = (c.obj i).map (y'.map f)
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

end InfinityCat
