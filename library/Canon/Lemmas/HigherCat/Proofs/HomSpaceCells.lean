/-
One morphism has an adjoint in a space of morphisms exactly when it has one in the whole space.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.RowsSegal
import Canon.Lemmas.Links3.Proofs.SegalSpace.FibreAdjoints

/-!
# Adjoints of one morphism in the spaces of morphisms

A `(k + 1)`-morphism of the space `X.homSpace a b` of morphisms between two objects is a
`(k + 2)`-morphism of `X`. In a complete n-fold Segal space it is a side of an adjunction there
exactly when it is one in `X`.

## Main definitions and results

* `HigherCat.homSpaceCells`: the morphisms of `X.homSpace a b` as morphisms of `X`.
* `HigherCat.exists_isAdjunctionCell_homSpace_iff`: their adjoints.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat.Bridge CobordismGeneral CobordismGeneral.Values
open CobordismLow.DimensionTwo.DualPart CobordismLurie.RecursiveAdjoints
open Published3.Links.FibreAdjoints

namespace HigherCat

variable {N : ℕ} (X : NUpleSimplicialSpace.{u} (N + 1)) (a b : X.Obj) (k : ℕ)

/-- The `(k + 1)`-morphisms of the space of morphisms from `a` to `b`, and those between them, as
morphisms of `X` of one dimension more: the paths that join their ends to `a` and `b` are
forgotten. -/
noncomputable def homSpaceCells : (X.homSpace a b).cells (k + 1) ⟶ X.cells (k + 2) :=
  cellsMap (k + 1) (hoPullbackFunctor.fst _ _) ≫ eqToHom (cells_curry_one X k.succ_pos)

/-- The cells of the space of morphisms are the homotopy fibre of the ends of the cells. -/
noncomputable def homSpaceFibre :
    (X.homSpace a b).cells k ≅ pairFibre (cellEnds k X) (cellPair k X a b) :=
  cellsHoPullback _ _ k ≪≫ hoPullbackRowsCongr (cellEnds k X) (cellsMap_eq_cellPair a b k)

/-- The inclusion of the homotopy fibre forgets the paths. -/
theorem homSpaceFibre_hom_comp :
    (homSpaceFibre X a b k).hom ≫ pairIncl (cellEnds k X) (cellPair k X a b) ≫
      pairFst (cellEnds k X) = cellsMap k (hoPullbackFunctor.fst _ _) := by
  have h₁ : pairIncl (cellEnds k X) (cellPair k X a b) ≫ pairFst (cellEnds k X) =
      hoPullbackRows.fst _ _ := (map_comp_fst _ _ _ _ _).trans (Category.comp_id _)
  rw [h₁]
  exact (Category.assoc _ _ _).trans (congrArg ((cellsHoPullback _ _ k).hom ≫ ·)
    (hoPullbackRowsCongr_hom_comp_fst _ (cellsMap_eq_cellPair a b k)))

variable {X a b k}

/-- Isomorphisms of bisimplicial spaces reflect adjunctions. -/
theorem isSide_of_iso {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} (e : Y ≅ Y')
    {i j : Fin 5} {f : levelPoint Y 1} (h : IsSide Y' i j (mapPoint e.hom f)) : IsSide Y i j f := by
  have h' : mapPoint e.inv (mapPoint e.hom f) = f :=
    congrArg (fun t => mapPoint t f) e.hom_inv_id
  exact h' ▸ h.map e.inv

/-- The levels in the first direction of an n-uple Segal space are n-uple Segal spaces. -/
theorem isNUpleSegal_curry_obj (hX : IsNUpleSegal X) (s : SimplexCategory) :
    IsNUpleSegal (X.curry.obj (op s)) := fun i l => by
  rw [NUpleSimplicialSpace.slice_curry_obj]
  exact hX _ _

/-- The point is an n-uple Segal space. -/
theorem isNUpleSegal_const_point :
    IsNUpleSegal ((Functor.const (Fin N → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u})) :=
  (isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩).1

/-- A product of n-uple Segal spaces is an n-uple Segal space. -/
theorem isNUpleSegal_tensor {A B : NUpleSimplicialSpace.{u} N} (hA : IsNUpleSegal A)
    (hB : IsNUpleSegal B) : IsNUpleSegal (A ⊗ B) :=
  (HigherFusion.isNUpleSegal_hoPullbackFunctor (toPoint A) (toPoint B) hA isNUpleSegal_const_point
    hB).of_iso (hoPullbackFunctorToPointIso A B)

/-- The spaces of morphisms of an n-uple Segal space are n-uple Segal spaces. -/
theorem isNUpleSegal_homSpace (hX : IsNUpleSegal X) (a b : X.Obj) :
    IsNUpleSegal (X.homSpace a b) :=
  HigherFusion.isNUpleSegal_hoPullbackFunctor _ _ (isNUpleSegal_curry_obj hX _)
    (isNUpleSegal_tensor (isNUpleSegal_curry_obj hX _) (isNUpleSegal_curry_obj hX _))
    isNUpleSegal_const_point

/-- A cell of the space of morphisms of an n-uple Segal space that is complete in the direction of
the 2-cells is a side of an adjunction when the edge under it is one. -/
theorem isSide_homSpace_of_fst (hX : IsNUpleSegal X) (h₀ : 0 < k) (hk : k < N)
    (hc : SatisfiesCSS X (⟨k, hk⟩ : Fin N).succ) {i j : Fin 5}
    (hij : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 3) {g : levelPoint ((X.homSpace a b).cells k) 1}
    (h : IsSide (NUpleSimplicialSpace.cells k (X.curry _⦋1⦌)) i j
      (mapPoint (cellsMap k (hoPullbackFunctor.fst _ _)) g)) :
    IsSide ((X.homSpace a b).cells k) i j g := by
  have hs := fun s : SimplexCategory => isNUpleSegal_curry_obj hX s
  have e : mapPoint (pairFst (cellEnds k X)) (mapPoint (pairIncl (cellEnds k X)
      (cellPair k X a b)) (mapPoint (homSpaceFibre X a b k).hom g)) =
        mapPoint (cellsMap k (hoPullbackFunctor.fst _ _)) g :=
    congrArg (fun t => mapPoint t g) (homSpaceFibre_hom_comp X a b k)
  exact isSide_of_iso (homSpaceFibre X a b k) (isSide_pairFibre (cellPair k X a b)
    (DualPart.isCompleteSegalSpace_cells_row hk ((hc.curry_obj ⦋0⦌).tensor (hc.curry_obj ⦋0⦌)))
    ((isNUpleSegal_tensor (hs _) (hs _)).isSegalSpace_cells_column h₀ hk)
    (DualPart.isCompleteSegalSpace_cells_row hk (hc.curry_obj ⦋1⦌))
    ((hs _).isSegalSpace_cells_column h₀ hk) hij _ (e.symm ▸ h))

/-- **Adjoints in a space of morphisms**: a morphism of `X.homSpace a b` is, up to a path, the left
or the right side of an adjunction there exactly when it is one in `X`. -/
theorem exists_isAdjunctionCell_homSpace_iff (hX : IsCompleteNFoldSegal X) (hk : k + 1 < N)
    {i j : Fin 5} (hij : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 3)
    (g : levelPoint ((X.homSpace a b).cells (k + 1)) 1) :
    (∃ ω, AdmitsAdjoints.IsAdjunctionCell ((X.homSpace a b).cells (k + 1)) ω ∧
        SSet.π₀.mk (edgeOf _ ω i j) = SSet.π₀.mk g) ↔
      ∃ ω, AdmitsAdjoints.IsAdjunctionCell (X.cells (k + 2)) ω ∧
        SSet.π₀.mk (edgeOf _ ω i j) = SSet.π₀.mk (mapPoint (homSpaceCells X a b k) g) :=
  ⟨IsSide.map (homSpaceCells X a b k), fun h => isSide_homSpace_of_fst hX.1.1 k.succ_pos hk
    (hX.2.2 _) hij (isSide_of_iso (eqToIso (cells_curry_one X k.succ_pos)) h)⟩

end HigherCat
