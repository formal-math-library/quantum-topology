import Canon.CobordismLurie.HomotopyBicategory.Proofs.FibreSimplices
import Canon.Lemmas.StatementNotions.HomotopyBicategory.SimplexSpaceMap

/-!
# Maps of n-fold Segal spaces and the pinned space

The proofs read the simplices over given objects of an n-fold Segal space in the pinned space of its
1- and 2-morphisms. A map of n-fold Segal spaces commutes with this.

## Main statements

* `Published2.Links.HigherCat.mapPoint_cellMark`: on objects.
* `Published2.Links.HigherCat.simplexSpaceMap_comp_simplexToPinned`: on simplices.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLurie StatementNotions

namespace Published2.Links.HigherCat

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 2)} (φ : X ⟶ Y)

/-- The mark of an object goes to the mark of its image. -/
theorem mapPoint_cellMark (x : X.Obj) :
    mapPoint (cellsMap 1 φ) (cellMark X x) = cellMark Y (objMap φ x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x)
    (φ.naturality (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op)

/-- The map from the simplices over given objects to the pinned space, as one map of homotopy fibre
products. -/
theorem simplexToPinned_app_eq {N : ℕ} (v : Fin (N + 1) → X.Obj) (b : SimplexCategoryᵒᵖ) :
    ∃ hf hg, (simplexToPinned X v).app b = hoPullback.map
      (f := ((firstRowFunctor n).map (vertexTuple X N)).app b)
      (g := ((firstRowFunctor n).map (objTuple X v)).app b)
      (f' := ((vertexLeg (X.cells 1)).app (op ⦋N⦌)).app b)
      (g' := ((markLeg (X.cells 1)).app (op ⦋N⦌)).app b)
      (((cellsRowsIso X).inv.app (op ⦋N⦌)).app b)
      ((marksPoint (X.cells 1) (cellMark X ∘ v)).app b)
      ((markTuple X (tuplePr _)).app b) hf hg := by
  have hf := leg_comp_markTuple X (l := vertexTuple X N) fun i => tupleLift_pr _ i
  have hg := point_comp_markTuple X (x := v) fun i => tupleLift_pr _ i
  exact ⟨congrArg (fun t => t.app b) hf, congrArg (fun t => t.app b) hg,
    congrArg (fun t => t.app b) ((hoPullbackFunctor.map_comp _ _ _ hf
      (hg.trans (Category.id_comp _).symm) _ _ _ ((Category.comp_id _).trans
        (Category.id_comp _).symm) (Category.comp_id _)).trans (hoPullbackFunctor.map_congr _ _
          (Category.comp_id _) (Category.id_comp _) (Category.comp_id _)))⟩

/-- The maps from the simplices over given objects to the pinned spaces commute with maps of n-fold
Segal spaces. -/
theorem simplexSpaceMap_comp_simplexToPinned {N : ℕ} {x : Fin (N + 1) → X.Obj}
    {y : Fin (N + 1) → Y.Obj} (h : ∀ i, objMap φ (x i) = y i) :
    (firstRowFunctor n).map (simplexSpaceMap φ h) ≫ simplexToPinned Y y =
      simplexToPinned X x ≫ (pinnedMap (cellsMap 1 φ)).app (op ⦋N⦌) := by
  have h₁ : vertexTuple X N ≫ tupleMap ((curryMap φ).app (op ⦋0⦌)) N =
      (curryMap φ).app (op ⦋N⦌) ≫ vertexTuple Y N := tuple_hom_ext fun i => by
    rw [Category.assoc, tupleMap_pr, Category.assoc, ← Category.assoc, tupleLift_pr, tupleLift_pr]
    exact curryMap_naturality φ _
  have h₂ : objTuple X x ≫ tupleMap ((curryMap φ).app (op ⦋0⦌)) N = 𝟙 _ ≫ objTuple Y y :=
    tuple_hom_ext fun i => by
      rw [Category.assoc, tupleMap_pr, Category.id_comp, ← Category.assoc, tupleLift_pr,
        tupleLift_pr, objPoint_comp_curryMap, h i]
  have h₃ : mapPoint (cellsMap 1 φ) ∘ cellMark X ∘ x = cellMark Y ∘ y :=
    funext fun i => (mapPoint_cellMark φ (x i)).trans (congrArg (cellMark Y) (h i))
  refine NatTrans.ext (funext fun b => ?_)
  obtain ⟨_, _, e⟩ := simplexToPinned_app_eq x b
  obtain ⟨_, _, e'⟩ := simplexToPinned_app_eq y b
  exact (hoPullback_map_square e e'
    (congrArg (fun t => (t.app (op ⦋N⦌)).app b) (vertexLeg_naturality (cellsMap 1 φ)))
    (congrArg (fun t => (t.app (op ⦋N⦌)).app b) (markLeg_naturality (cellsMap 1 φ)))
    (congrArg (fun t => ((firstRowFunctor n).map t).app b) h₁)
    (congrArg (fun t => ((firstRowFunctor n).map t).app b) h₂)
    (φ.naturality (cellsIndexIso ⦋N⦌ b.unop).hom.op)
    (congrArg (fun v => (marksPoint (Y.cells 1) v).app b) h₃)
    (vertexPower.hom_ext fun i =>
      (congrArg (((firstRowFunctor n).map (tuplePr (X.curry _⦋0⦌) i)).app b ≫ ·)
        (φ.naturality (cellsIndexIso ⦋0⦌ b.unop).hom.op)).trans
        (congrArg (fun t => ((firstRowFunctor n).map t).app b ≫
          ((cellsRowsIso Y).inv.app (op ⦋0⦌)).app b)
          (tupleMap_pr ((curryMap φ).app (op ⦋0⦌)) i)).symm)).symm

end Published2.Links.HigherCat
