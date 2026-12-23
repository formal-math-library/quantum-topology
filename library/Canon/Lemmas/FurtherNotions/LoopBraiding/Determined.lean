/-
The braiding of a category of double loops is determined by its comparisons.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.LoopUnique

/-!
# The comparisons of double loops determine the braiding

Let `c` and `c'` exhibit `B` and `B'` as categories of endomorphisms of the identity of an object
`x` of a complete fold Segal space.  Every monoidal functor `B ⥤ B'` that carries the comparisons of
composition to one another is braided.  For the identity functor: a monoidal category has at most
one braiding with which given comparisons of composition extend to composition along `x`.

* `FurtherNotions.LoopBraiding.map_braiding`: such a functor is braided.
-/

universe u v w v' w'

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherFusion
  HigherCat.NUpleSimplicialSpace
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace FurtherNotions.LoopBraiding

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}
  {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B'] [BraidedCategory B']
  (c : GridComparisons X x B) (c' : GridComparisons X x B')

/-- A monoidal functor that carries the comparisons of composition along the identity of `x` to one
another is braided. -/
theorem map_braiding (hX : IsCompleteNFoldSegal X) {H : B ⥤ B'} [H.Monoidal]
    {α : c.realize ⋙ H ≅ c'.realize}
    (hH : IsReadingMap c.toEndComparisons.toReading c'.toEndComparisons.toReading H α) (a b : B) :
    μ H a b ≫ H.map (β_ a b).hom = (β_ (H.obj a) (H.obj b)).hom ≫ μ H b a := by
  obtain ⟨θ, hn, h₁, ht, hW⟩ := exists_horizontal_comparison c c' hX hH
  let u (Z : hoCat (gridSpace X x ⦋0⦌ ⦋1⦌)) : H.obj (𝟙_ B) ⟶ 𝟙_ B' :=
    H.map (c.horizontalUnitIso.app Z).hom ≫
      α.hom.app (cellArrow X x (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌) Z) ≫
        (c'.horizontalUnitIso.app Z).inv
  have hu : ∀ Z Z', u Z = u Z' := fun Z Z' => by
    obtain ⟨f⟩ : Nonempty (Z ⟶ Z') := (unique_hom_rowZero hX x Z Z').map fun e => e.default
    exact conjugate_eq α _ ((c.horizontalUnitIso.hom.naturality f).symm.trans (Category.id_comp _))
      ((c'.horizontalUnitIso.inv.naturality f).trans (Category.comp_id _))
  have hsurj : ∀ b : B, ∃ T, Nonempty (c.realize.obj (cellArrow X x (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) T) ≅ b) :=
    fun b => by
      have := isEquivalence_cellSingle (x := x) hX
      have := c.isEquivalence
      exact ⟨_, ⟨((hoCat.map (gridColumn X x (b := ⦋1⦌) (𝟙 ⦋1⦌)) ⋙
        hoCat.map (chainEdge (X.idHom x) (𝟙 ⦋1⦌))) ⋙ c.realize).objObjPreimageIso b⟩⟩
  obtain ⟨T₀, -⟩ := hsurj (𝟙_ B)
  refine map_braiding_of_interchange H θ hn ?_ ?_ ht a b
  · refine comparison_eq_delta_right θ hn h₁
      (w := u ((hoCat.map (gridMap X x (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T₀))
      fun b => ?_
    obtain ⟨T, hT⟩ := hsurj b
    refine ⟨_, hT, ?_⟩
    rw [hu _ ((hoCat.map (gridMap X x (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T)]
    obtain ⟨ea, eq, er, e⟩ := horizontalRightUnitor_cell c T
    obtain ⟨ea', eq', er', e'⟩ := horizontalRightUnitor_cell c' T
    exact comparison_unit_right θ hn _ _ (α.app _) _ e e'
      (comparison_transport α θ ea eq er.symm (hW _) rfl rfl)
  · refine comparison_eq_delta_left θ hn h₁
      (w := u ((hoCat.map (gridMap X x (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T₀))
      fun b => ?_
    obtain ⟨T, hT⟩ := hsurj b
    refine ⟨_, hT, ?_⟩
    rw [hu _ ((hoCat.map (gridMap X x (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T)]
    obtain ⟨eq, ea, er, e⟩ := horizontalLeftUnitor_cell c T
    obtain ⟨eq', ea', er', e'⟩ := horizontalLeftUnitor_cell c' T
    exact comparison_unit_left θ hn _ _ (α.app _) _ e e'
      (comparison_transport α θ eq ea er.symm (hW _) rfl rfl)

end FurtherNotions.LoopBraiding
