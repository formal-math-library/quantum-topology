import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.CoherentExchange

/-!
# The exchange for n-uple simplicial spaces of coherent transformations

Let `N` be a diagram of simplicial sets on `M` that depends contravariantly on an object of `O`.
The homotopy coherent transformations out of the bar construction of a diagram `X` of sets and `N`,
with the walking cells in the remaining directions, are those from `X` into the maps out of `N`.

## Main definitions and results

* `HigherCat.coherentHomExchange X N G`: the map of n-uple simplicial spaces.
* `HigherCat.isIso_coherentHomExchange`: it is an isomorphism.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SatakeTheory.AnimatedEquivalence

noncomputable section

namespace HigherCat

/-- Restriction along an isomorphism of diagrams is an isomorphism. -/
theorem coherentNat.isIso_precomp {D : Type} [SmallCategory D] {F F' : D ⥤ SSet.{0}} (φ : F' ⟶ F)
    [IsIso φ] (G : D ⥤ SSet.{0}) : IsIso (coherentNat.precomp φ G) :=
  ⟨coherentNat.precomp (inv φ) G, by
    rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id], by
    rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩

variable {n : ℕ} {O M : Type} [SmallCategory O] [SmallCategory M]
  (X : O × (Fin n → SimplexCategory)ᵒᵖ ⥤ Type) (N : Oᵒᵖ ⥤ M ⥤ SSet.{0})
  (G : M × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0})

/-- The cells of the walking cells, as a diagram on a product. -/
abbrev cellsOver (O : Type) [SmallCategory O] (κ : Fin n → SimplexCategory) :
    O × (Fin n → SimplexCategory)ᵒᵖ ⥤ Type :=
  CategoryTheory.Prod.snd O _ ⋙ (NUpleSimplicialSpace.cellSet n).obj κ ⋙ uliftFunctor.{0, 0}

/-- The cells of a simplex of the bar construction of a product with a walking cell. -/
def barCell (κ : Fin n → SimplexCategory) :
    bimoduleBar (X ⊗ cellsOver O κ) N ⟶
      CategoryTheory.Prod.snd M _ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj κ where
  app e :=
    { app := fun Δ => ↾fun (s : BarSimplex (N.flip.obj e.1)
        ((currySecond (X ⊗ cellsOver O κ)).obj e.2) Δ.unop.len Δ) => s.1.2.2
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun ⟨⟨_, x⟩, _⟩ =>
        Functor.map_id_apply ((NUpleSimplicialSpace.cellSet n).obj κ ⋙ uliftFunctor.{0, 0}) _ x.2 }
  naturality _ _ _ := rfl

/-- The bar construction of a product with a walking cell is the product of the bar
construction. -/
def barCells (κ : Fin n → SimplexCategory) :
    bimoduleBar (X ⊗ cellsOver O κ) N ⟶ bimoduleBar X N ⊗
      (CategoryTheory.Prod.snd M _ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj κ) :=
  lift (bimoduleBar.mapLeft (fst _ _) N) (barCell X N κ)

/-- The comparison is an isomorphism. -/
instance isIso_barCells (κ : Fin n → SimplexCategory) : IsIso (barCells X N κ) := by
  have : ∀ e, IsIso ((barCells X N κ).app e) := fun e => by
    have : ∀ Δ, IsIso (((barCells X N κ).app e).app Δ) := fun Δ => by
      let g : ((bimoduleBar X N).obj e).obj Δ × (cellsOver M κ).obj e →
          ((bimoduleBar (X ⊗ cellsOver O κ) N).obj e).obj Δ := fun ⟨⟨⟨c, x⟩, y⟩, t⟩ =>
        (⟨⟨c, (x, t)⟩, y⟩ : BarSimplex (N.flip.obj e.1)
          ((currySecond (X ⊗ cellsOver O κ)).obj e.2) Δ.unop.len Δ)
      exact (isIso_iff_bijective _).2
        (Function.bijective_iff_has_inverse.2 ⟨g, fun _ => rfl, fun _ => rfl⟩)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- A discrete diagram times a walking cell. -/
def discreteCells (κ : Fin n → SimplexCategory) :
    (X ⋙ discrete) ⊗ (CategoryTheory.Prod.snd O _ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj κ) ⟶
      (X ⊗ cellsOver O κ) ⋙ discrete where
  app _ :=
    { app := fun _ => ↾fun z => z
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

instance isIso_discreteCells (κ : Fin n → SimplexCategory) : IsIso (discreteCells X κ) := by
  have : ∀ e, IsIso ((discreteCells X κ).app e) := fun e => by
    have : ∀ Δ, IsIso (((discreteCells X κ).app e).app Δ) := fun Δ =>
      (isIso_iff_bijective _).2 Function.bijective_id
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The exchange with a walking cell. -/
def cellExchange (κ : Fin n → SimplexCategory) :
    coherentNat (bimoduleBar X N ⊗
        (CategoryTheory.Prod.snd M _ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj κ)) G ⟶
      coherentNat ((X ⋙ discrete) ⊗
        (CategoryTheory.Prod.snd O _ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj κ))
          (coherentMaps N G) :=
  coherentNat.precomp (barCells X N κ) G ≫ coherentExchange (X ⊗ cellsOver O κ) N G ≫
    coherentNat.precomp (discreteCells X κ) (coherentMaps N G)

/-- The exchange with a walking cell is an isomorphism. -/
theorem isIso_cellExchange (κ : Fin n → SimplexCategory) : IsIso (cellExchange X N G κ) :=
  IsIso.comp_isIso' (coherentNat.isIso_precomp (barCells X N κ) G)
    (IsIso.comp_isIso' (isIso_coherentExchange (X ⊗ cellsOver O κ) N G)
      (coherentNat.isIso_precomp (discreteCells X κ) (coherentMaps N G)))

/-- The exchange is natural in the walking cell. -/
theorem precomp_cellExchange {κ κ' : Fin n → SimplexCategory} (f : κ' ⟶ κ) :
    coherentNat.precomp (bimoduleBar X N ◁ Functor.whiskerLeft (CategoryTheory.Prod.snd M _)
        ((NUpleSimplicialSpace.cell.{0} n).map f)) G ≫ cellExchange X N G κ' =
      cellExchange X N G κ ≫ coherentNat.precomp ((X ⋙ discrete) ◁ Functor.whiskerLeft
        (CategoryTheory.Prod.snd O _) ((NUpleSimplicialSpace.cell.{0} n).map f))
          (coherentMaps N G) := by
  let t : cellsOver O κ' ⟶ cellsOver O κ := Functor.whiskerLeft _
    (Functor.whiskerRight ((NUpleSimplicialSpace.cellSet n).map f) uliftFunctor.{0, 0})
  have h₁ : barCells X N κ' ≫ (bimoduleBar X N ◁ Functor.whiskerLeft
      (CategoryTheory.Prod.snd M _) ((NUpleSimplicialSpace.cell.{0} n).map f)) =
    bimoduleBar.mapLeft (X ◁ t) N ≫ barCells X N κ := rfl
  have h₂ : discreteCells X κ' ≫ Functor.whiskerRight (X ◁ t) discrete =
    ((X ⋙ discrete) ◁ Functor.whiskerLeft (CategoryTheory.Prod.snd O _)
      ((NUpleSimplicialSpace.cell.{0} n).map f)) ≫ discreteCells X κ := rfl
  have h₃ := precomp_coherentExchange (N := N) (G := G) (X ◁ t)
  rw [cellExchange, ← Category.assoc, ← coherentNat.precomp_comp, h₁, coherentNat.precomp_comp,
    cellExchange]
  simp only [Category.assoc]
  rw [← coherentNat.precomp_comp, ← h₂, coherentNat.precomp_comp, reassoc_of% h₃]

/-- Coherent transformations out of the bar construction of `X` and `N` are those of `X` into the
maps out of `N`, as n-uple simplicial spaces. -/
def coherentHomExchange :
    coherentHom (CategoryTheory.Prod.snd M _) (bimoduleBar X N) G ⟶
      coherentHom (CategoryTheory.Prod.snd O _) (X ⋙ discrete) (coherentMaps N G) where
  app κ := cellExchange X N G κ.unop
  naturality _ _ f := precomp_cellExchange X N G f.unop

/-- The exchange is an isomorphism. -/
theorem isIso_coherentHomExchange : IsIso (coherentHomExchange X N G) := by
  have : ∀ κ, IsIso ((coherentHomExchange X N G).app κ) := fun κ => isIso_cellExchange X N G κ.unop
  exact NatIso.isIso_of_isIso_app _

end HigherCat
