import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.KanExtension.DualFamily

/-!
# Transformations as functors on pairs with a level

A transformation between functors on `J` is a functor on the pairs of an object of `J` and a level
`0` or `1`.  At the two levels it is the source and the target by definition.

## Main definitions and results

* `FurtherNotions.BimoduleTuples.levels α`: the functor.
* `FurtherNotions.BimoduleTuples.timesJoin_nerveMap_levels`: its chains are those of the transformation.
-/

universe v'' w'' v' w' v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FurtherNotions.BimoduleTuples

variable {J : Type w} [Category.{v} J] {C : Type w'} [Category.{v'} C] {F₀ F₁ : J ⥤ C} (α : F₀ ⟶ F₁)

/-- No map goes down from the last level. -/
theorem not_down {j j' : J} (f : (j, (1 : Fin 2)) ⟶ (j', (0 : Fin 2))) : False :=
  absurd (show (1 : Fin 2) ≤ 0 from leOfHom f.2) (by decide)

/-- A transformation as a functor on the pairs of an index and a level. -/
def levels : J × Fin 2 ⥤ C where
  obj
    | (j, 0) => F₀.obj j
    | (j, 1) => F₁.obj j
  map {p p'} f :=
    match p, p', f with
    | (_, 0), (_, 0), f => F₀.map f.1
    | (_, 0), (j, 1), f => F₀.map f.1 ≫ α.app j
    | (_, 1), (_, 1), f => F₁.map f.1
    | (_, 1), (_, 0), f => (not_down f).elim
  map_id
    | (_, 0) => F₀.map_id _
    | (_, 1) => F₁.map_id _
  map_comp {p p' p''} f g := by
    obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := p'
    obtain ⟨k, c⟩ := p''
    match a, b, c, f, g with
    | 0, 0, 0, f, g => exact F₀.map_comp f.1 g.1
    | 0, 0, 1, f, g =>
      exact (congrArg (· ≫ _) (F₀.map_comp f.1 g.1)).trans (Category.assoc _ _ _)
    | 0, 1, 1, f, g =>
      refine (congrArg (· ≫ _) (F₀.map_comp f.1 g.1)).trans ((Category.assoc _ _ _).trans ?_)
      exact (congrArg (_ ≫ ·) (α.naturality g.1)).trans (Category.assoc _ _ _).symm
    | 1, 1, 1, f, g => exact F₁.map_comp f.1 g.1
    | 1, 0, 0, f, _ => exact (not_down f).elim
    | 1, 0, 1, f, _ => exact (not_down f).elim
    | 0, 1, 0, _, g => exact (not_down g).elim
    | 1, 1, 0, _, g => exact (not_down g).elim

/-- At the first level there is the source. -/
theorem sectL_zero_levels : CategoryTheory.Prod.sectL J (0 : Fin 2) ⋙ levels α = F₀ :=
  rfl

/-- At the last level there is the target. -/
theorem sectL_one_levels : CategoryTheory.Prod.sectL J (1 : Fin 2) ⋙ levels α = F₁ :=
  rfl

/-- A transformation as a functor is the uncurried one. -/
theorem levels_eq :
    levels α =
      CategoryTheory.Prod.swap J (Fin 2) ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ α) := by
  refine Functor.hext (fun ⟨j, a⟩ => ?_) fun ⟨i, a⟩ ⟨j, b⟩ f => ?_
  · match a with
    | 0 => rfl
    | 1 => rfl
  · match a, b, f with
    | 0, 0, f => exact heq_of_eq (Category.id_comp (F₀.map f.1)).symm
    | 0, 1, f => exact heq_of_eq (α.naturality f.1)
    | 1, 1, f => exact heq_of_eq (Category.id_comp (F₁.map f.1)).symm
    | 1, 0, f => exact (not_down f).elim

/-- Levels commute with functors. -/
theorem levels_comp {D : Type w''} [Category.{v''} D] (F : C ⥤ D) :
    levels α ⋙ F = levels (Functor.whiskerRight α F) := by
  refine Functor.hext (fun ⟨j, a⟩ => ?_) fun ⟨i, a⟩ ⟨j, b⟩ f => ?_
  · match a with
    | 0 => rfl
    | 1 => rfl
  · match a, b, f with
    | 0, 0, f => rfl
    | 0, 1, f => exact heq_of_eq (F.map_comp _ _)
    | 1, 1, f => rfl
    | 1, 0, f => exact (not_down f).elim

/-- Levels commute with changes of the index. -/
theorem prod_levels {K : Type w''} [Category.{v''} K] (F : K ⥤ J) :
    F.prod (𝟭 (Fin 2)) ⋙ levels α = levels (Functor.whiskerLeft F α) := by
  refine Functor.hext (fun ⟨j, a⟩ => ?_) fun ⟨i, a⟩ ⟨j, b⟩ f => ?_
  · match a with
    | 0 => rfl
    | 1 => rfl
  · match a, b, f with
    | 0, 0, f => rfl
    | 0, 1, f => rfl
    | 1, 1, f => rfl
    | 1, 0, f => exact (not_down f).elim

/-- The chains of a transformation as a functor are those of the transformation. -/
theorem timesJoin_nerveMap_levels {J C : Type w} [Category.{0} J] [Category.{0} C] {F₀ F₁ : J ⥤ C}
    (α : F₀ ⟶ F₁) : KanExtension.timesJoin J 1 ≫ nerveMap (levels α) = nerveHomotopy α :=
  SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => congrArg (fun L : J × Fin 2 ⥤ C =>
    (show ComposableArrows (J × Fin 2) n.unop.len from (KanExtension.timesJoin J 1).app n x) ⋙ L)
    (levels_eq α)

end FurtherNotions.BimoduleTuples
