/-
Double loops at an object of a multiple simplicial space with one object and one arrow.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.ChainProjections

/-!
# Double loops where there is one object and one arrow

When the levels of a multiple simplicial space with first or second index `0` are points, the
chains and grids of endomorphisms of the identity of an object are its levels.

* `FurtherNotions.CircleModels.cellFst`, `FurtherNotions.CircleModels.columnFst`,
  `FurtherNotions.CircleModels.gridFst`: the projections of the double loops, of the chains of double
  loops in one column and of the grids to the levels.
* `FurtherNotions.CircleModels.chainEdge_comp_cellFst`,
  `FurtherNotions.CircleModels.gridColumn_comp_columnFst`,
  `FurtherNotions.CircleModels.gridMap_comp_gridFst`: they commute with the structure maps.
* `FurtherNotions.CircleModels.isIso_cellFst`, `FurtherNotions.CircleModels.isIso_columnFst`,
  `FurtherNotions.CircleModels.isIso_gridFst`: they are isomorphisms.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion

noncomputable section

namespace FurtherNotions.CircleModels

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 3)) (x : X.Obj)

/-- The level of a multiple simplicial space at the first two indices. -/
abbrev level (a b : SimplexCategory) : NUpleSimplicialSpace.{u} (n + 1) :=
  (X.curry.obj (op a)).curry.obj (op b)

/-- The structure map of the levels in the second direction. -/
abbrev levelSecond (a : SimplexCategory) {b b' : SimplexCategory} (ψ : b' ⟶ b) :
    level X a b ⟶ level X a b' :=
  (X.curry.obj (op a)).curry.map ψ.op

/-- The structure map of the levels in the first direction. -/
abbrev levelFirst {a a' : SimplexCategory} (φ : a' ⟶ a) (b : SimplexCategory) :
    level X a b ⟶ level X a' b :=
  (curryMap (X.curry.map φ.op)).app (op b)

/-- The projection from the arrows of `x`, at a second index, to the levels. -/
def rowFst (b : SimplexCategory) : (X.homSpace x x).curry.obj (op b) ⟶ level X ⦋1⦌ b :=
  (curryMap (homSpaceFst X x x)).app (op b)

/-- The projection from the endomorphisms of the identity of `x` to the level of one by one
cells. -/
def cellFst : (X.homSpace x x).homSpace (X.idHom x) (X.idHom x) ⟶ level X ⦋1⦌ ⦋1⦌ :=
  homSpaceFst (X.homSpace x x) (X.idHom x) (X.idHom x) ≫ rowFst X x ⦋1⦌

/-- The projection from the chains of endomorphisms of the identity of `x` to the levels. -/
def columnFst (b : SimplexCategory) :
    endChainSpace (X.homSpace x x) (X.idHom x) b ⟶ level X ⦋1⦌ b :=
  chainsFst (X.idHom x) b ≫ rowFst X x b

/-- The projection from the grids to the levels. -/
def gridFst (a b : SimplexCategory) : gridSpace X x a b ⟶ level X a b :=
  chainsFst (idChain X x a) b ≫ (curryMap (chainsFst x a)).app (op b)

/-- Restriction along a column. -/
theorem map_comp_rowFst {b b' : SimplexCategory} (ψ : b' ⟶ b) :
    (X.homSpace x x).curry.map ψ.op ≫ rowFst X x b' = rowFst X x b ≫ levelSecond X ⦋1⦌ ψ :=
  (curryMap (homSpaceFst X x x)).naturality ψ.op

/-- An edge of a chain, read in the levels. -/
theorem chainEdge_comp_cellFst {b : SimplexCategory} (f : ⦋1⦌ ⟶ b) :
    chainEdge (X.idHom x) f ≫ cellFst X x = columnFst X x b ≫ levelSecond X ⦋1⦌ f := by
  refine Eq.trans ?_ ((congrArg (chainsFst _ b ≫ ·) (map_comp_rowFst X x f)).trans
    (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ rowFst X x ⦋1⦌) (chainEdge_comp_fst _ f)).trans (Category.assoc _ _ _))

/-- A column of a grid, read in the levels. -/
theorem gridColumn_comp_columnFst {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    gridColumn X x f (b := b) ≫ columnFst X x b = gridFst X x a b ≫ levelFirst X f b := by
  have h : (curryMap (chainEdge x f)).app (op b) ≫ rowFst X x b =
      (curryMap (chainsFst x a)).app (op b) ≫ levelFirst X f b := by
    unfold rowFst levelFirst
    rw [← NatTrans.comp_app, ← curryMap_comp, ← NatTrans.comp_app, ← curryMap_comp]
    exact congrArg (fun t => (curryMap t).app (op b)) (chainEdge_comp_fst _ f)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ rowFst X x b) (endChainsPush_comp_chainsFst _
    (objMap_chainEdge_idChain x f) b)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg _ h).trans (Category.assoc _ _ _).symm)

/-- The image of a grid, read in the levels. -/
theorem gridMap_comp_gridFst {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b) :
    gridMap X x φ ψ ≫ gridFst X x a' b' =
      gridFst X x a b ≫ levelFirst X φ b ≫ levelSecond X a' ψ := by
  have h : (curryMap (endChainsMap x φ)).app (op b) ≫ (curryMap (chainsFst x a')).app (op b) =
      (curryMap (chainsFst x a)).app (op b) ≫ levelFirst X φ b := by
    unfold levelFirst
    rw [← NatTrans.comp_app, ← curryMap_comp, ← NatTrans.comp_app, ← curryMap_comp,
      endChainsMap_comp_chainsFst]
  have h₁ : gridMap X x φ ψ ≫ chainsFst (idChain X x a') b' =
      chainsFst (idChain X x a) b ≫ (curryMap (endChainsMap x φ)).app (op b) ≫
        (endChainSpace X x a').curry.map ψ.op :=
    (Category.assoc _ _ _).trans ((congrArg (endChainsPush (endChainsMap x φ) _ b ≫ ·)
      (endChainsMap_comp_chainsFst _ ψ)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (endChainsPush_comp_chainsFst _ _ b)).trans (Category.assoc _ _ _))))
  have h₂ : (endChainSpace X x a').curry.map ψ.op ≫ (curryMap (chainsFst x a')).app (op b') =
      (curryMap (chainsFst x a')).app (op b) ≫ levelSecond X a' ψ :=
    (curryMap (chainsFst x a')).naturality ψ.op
  have key := (congrArg ((curryMap (endChainsMap x φ)).app (op b) ≫ ·) h₂).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ levelSecond X a' ψ) h).trans
      (Category.assoc _ _ _)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg _ ((Category.assoc _ _ _).trans key)).trans ?_)))
  exact (Category.assoc _ _ _).symm

section Points

variable (h₀ : ∀ j, IsTerminal ((X.curry.obj (op ⦋0⦌)).obj j))
  (h₁ : ∀ a j, IsTerminal ((level X a ⦋0⦌).obj j))

include h₀

/-- With one object, the projection from the arrows of `x` to the levels is an isomorphism. -/
theorem isIso_rowFst (b : SimplexCategory) : IsIso (rowFst X x b) :=
  have := isIso_homSpaceFst X x x h₀
  isIso_curryMap_app _ b

/-- With one object, the projection from the chains of arrows of `x` is an isomorphism. -/
theorem isIso_chainsFst (a : SimplexCategory) : IsIso (chainsFst (Y := X) x a) :=
  isIso_hoPullbackFunctor_fst (fun j => IsTerminal.isTerminalObj ((evaluation _ SSet.{u}).obj j) _
    (isTerminalPi _ fun _ => isTerminalOfLevels h₀)) _ _

include h₁

/-- The double loops are the one by one cells. -/
theorem isIso_cellFst : IsIso (cellFst X x) :=
  have := isIso_rowFst X x h₀
  @IsIso.comp_isIso _ _ _ _ _ _ _
    (isIso_homSpaceFst (X.homSpace x x) (X.idHom x) (X.idHom x) fun j =>
      IsTerminal.ofIso (h₁ ⦋1⦌ j) (asIso ((rowFst X x ⦋0⦌).app j)).symm)
    (isIso_rowFst X x h₀ ⦋1⦌)

/-- The chains of double loops in one column are the levels. -/
theorem isIso_columnFst (b : SimplexCategory) : IsIso (columnFst X x b) :=
  have := isIso_rowFst X x h₀
  @IsIso.comp_isIso _ _ _ _ _ _ _
    (isIso_hoPullbackFunctor_fst (fun j => IsTerminal.isTerminalObj
      ((evaluation _ SSet.{u}).obj j) _ (isTerminalPi _ fun _ => isTerminalOfLevels fun k =>
        IsTerminal.ofIso (h₁ ⦋1⦌ k) (asIso ((rowFst X x ⦋0⦌).app k)).symm)) _ _)
    (isIso_rowFst X x h₀ b)

/-- The grids are the levels. -/
theorem isIso_gridFst (a b : SimplexCategory) : IsIso (gridFst X x a b) := by
  have h := isIso_chainsFst X x h₀ a
  have h' := fun b => isIso_curryMap_app (chainsFst (Y := X) x a) b
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_hoPullbackFunctor_fst (fun j =>
    IsTerminal.isTerminalObj ((evaluation _ SSet.{u}).obj j) _ (isTerminalPi _ fun _ =>
      isTerminalOfLevels fun k => ?_)) _ _) (h' b)
  have := h' ⦋0⦌
  exact IsTerminal.ofIso (h₁ a k)
    (asIso (((curryMap (chainsFst (Y := X) x a)).app (op ⦋0⦌)).app k)).symm

end Points

end FurtherNotions.CircleModels
