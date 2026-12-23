import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.GridSplit

/-!
# Grids of boxes as pairs of grids

A grid of boxes in the standard `(k + l)`-cube is the pair of its grids in the first `k` and in
the last `l` directions.  The cells are the pairs of cells, numbered lexicographically.

## Main definitions and results

* `FurtherNotions.Additivity.GridPairs.pairGrid k l`: the functor to pairs of grids.
* `FurtherNotions.Additivity.GridPairs.isEquivalence_gridPairMap`: on nerves it is an equivalence.
* `FurtherNotions.Additivity.GridPairs.cells_map_pair_iff`: the cells of a morphism are those of its two
  components.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat FactorizationHomology

noncomputable section

namespace FurtherNotions.Additivity.GridPairs

/-! ### Directions of a grid -/

/-- The intervals of a grid in one direction. -/
abbrev Row : Type :=
  Σ I : SimplexCategory, {p : (Fin I.len → ℝ) × (Fin I.len → ℝ) //
    (∀ l, -1 < p.1 l ∧ p.1 l < 1 ∧ -1 < p.2 l ∧ p.2 l < 1 ∧ p.1 l < p.2 l) ∧
      ∀ l l', l < l' → p.2 l < p.1 l'}

variable {m n k l : ℕ}

/-- The intervals of a grid in its directions. -/
def rows (g : CubeGrid.{u} n) (i : Fin n) : Row :=
  ⟨g.shape i, (g.lo i, g.hi i), fun j => g.2.1 i j, fun j j' h => g.2.2 i j j' h⟩

/-- The grid with given intervals in its directions. -/
def ofRows (r : Fin n → Row) : CubeGrid.{u} n :=
  ⟨⟨(DeltaN.toOverZero.{u} n).obj (DeltaN.of fun i => (r i).1), fun i => (r i).2.1.1,
    fun i => (r i).2.1.2⟩, fun i j => (r i).2.2.1 j, fun i j j' h => (r i).2.2.2 j j' h⟩

/-- A grid is the grid of its intervals. -/
def ofRowsIso (g : CubeGrid.{u} n) : ofRows (rows g) ≅ g :=
  FieldTheoryResults.DefectTriple.gridIso (g := ofRows (rows g)) (g' := g) (fun i => 𝟙 (g.shape i))
    (fun i => 𝟙 (g.shape i)) (fun _ => Category.id_comp _) (fun _ => Category.id_comp _)
    (fun i j j' h => by
      obtain rfl : j = j' := Fin.succ_inj.1 ((HigherCat.cutIndex_id _).symm.trans h)
      exact ⟨le_rfl, le_rfl⟩)
    (fun i j j' h => by
      obtain rfl : j = j' := Fin.succ_inj.1 ((HigherCat.cutIndex_id _).symm.trans h)
      exact ⟨le_rfl, le_rfl⟩)

/-- The grid of some of the directions. -/
def someRows (e : Fin m → Fin n) : CubeGrid.{u} n ⥤ CubeGrid.{u} m where
  obj g := ofRows fun i => rows g (e i)
  map {g g'} f := ⟨(DeltaN.toOverZero.{u} m).map (X := DeltaN.of fun i => g'.shape (e i))
    (Y := DeltaN.of fun i => g.shape (e i)) fun i => f.1.left (e i),
    fun i j j' h => f.2 (e i) j j' h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (k l) in
/-- A grid as the pair of its grids in the first and in the last directions. -/
def pairGrid : CubeGrid.{u} (k + l) ⥤ CubeGrid.{u} k × CubeGrid.{u} l :=
  (someRows (Fin.castAdd l)).prod' (someRows (Fin.natAdd k))

instance faithful_pairGrid : (pairGrid.{u} k l).Faithful where
  map_injective {g g'} f f' h := by
    refine Subtype.ext (Over.OverMorphism.ext (funext fun i => ?_))
    induction i using Fin.addCases with
    | left i => exact congrArg (fun p => p.1.1.left i) h
    | right i => exact congrArg (fun p => p.2.1.left i) h

instance full_pairGrid : (pairGrid.{u} k l).Full where
  map_surjective {g g'} p := by
    let f : ∀ i, g'.shape i ⟶ g.shape i :=
      Fin.addCases (fun i => p.1.1.left i) fun i => p.2.1.left i
    have h₁ : ∀ i, f (Fin.castAdd l i) = p.1.1.left i := fun i => Fin.addCases_left i
    have h₂ : ∀ i, f (Fin.natAdd k i) = p.2.1.left i := fun i => Fin.addCases_right i
    refine ⟨⟨Over.homMk f (DeltaN.hom_zero_ext _ _), fun i => ?_⟩, Prod.ext
      (Subtype.ext (Over.OverMorphism.ext (funext h₁)))
      (Subtype.ext (Over.OverMorphism.ext (funext h₂)))⟩
    change ∀ (j : Fin (g.shape i).len) (j' : Fin (g'.shape i).len),
      HigherCat.cutIndex (f i).toOrderHom j.succ = j'.succ → _
    induction i using Fin.addCases with
    | left i => rw [h₁]; exact fun j j' h => p.1.2 i j j' h
    | right i => rw [h₂]; exact fun j j' h => p.2.2 i j j' h

instance essSurj_pairGrid : (pairGrid.{u} k l).EssSurj where
  mem_essImage p := ⟨ofRows (Fin.append (rows p.1) (rows p.2)), ⟨Iso.prod
    (eqToIso (congrArg ofRows (funext fun i => Fin.append_left _ _ i)) ≪≫ ofRowsIso p.1)
    (eqToIso (congrArg ofRows (funext fun i => Fin.append_right _ _ i)) ≪≫ ofRowsIso p.2)⟩⟩

variable (k l) in
/-- A chain of grids as the pair of its two chains. -/
def gridPairMap : nerve (CubeGrid.{u} (k + l)) ⟶ nerve (CubeGrid.{u} k) ⊗ nerve (CubeGrid.{u} l) :=
  nerveMap (pairGrid k l) ≫ (nerveProdIso _ _).hom

/-- Splitting chains of grids is an equivalence. -/
theorem isEquivalence_gridPairMap : IsEquivalence (gridPairMap.{u} k l) := by
  have : (pairGrid.{u} k l).IsEquivalence := { }
  exact (CoherentNerve.isEquivalence_nerveMap (pairGrid.{u} k l).asEquivalence).comp
    (isEquivalence_of_isIso (nerveProdIso (CubeGrid.{u} k) (CubeGrid.{u} l)).hom)

/-! ### Cells -/

/-- The number of a cell is that of its last coordinate plus the number of intervals in the last
direction times the number of the cell of the other coordinates. -/
theorem cellEquiv_last (I : Fin (n + 1) → SimplexCategory) (c : DeltaN.Cell I) :
    (DeltaN.cellEquiv I c : ℕ) = c (Fin.last n) + (I (Fin.last n)).len *
      DeltaN.cellEquiv (fun i => I i.castSucc) fun i => c i.castSucc := by
  rw [DeltaN.cellEquiv_val, DeltaN.cellEquiv_val, Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · rw [Fin.rev_zero]
    exact mul_one _
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.rev_succ, mul_left_comm]
    congr 1
    refine (Fin.prod_univ_succ (n := i) _).trans ?_
    refine congrArg₂ (· * ·) (congrArg (fun j => (I j).len) (Fin.rev_zero n))
      (Finset.prod_congr rfl fun j _ => congrArg (fun j => (I j).len) ?_)
    exact Fin.rev_succ (Fin.castLE i.is_lt.le j)

/-- The number of a cell is lexicographic in its first and its last coordinates. -/
theorem cellEquiv_pair (I : Fin (k + l) → SimplexCategory) (c : DeltaN.Cell I) :
    (DeltaN.cellEquiv I c : ℕ) =
      DeltaN.cellEquiv (fun i => I (Fin.natAdd k i)) (fun i => c (Fin.natAdd k i)) +
        DeltaN.numCells (fun i => I (Fin.natAdd k i)) *
          DeltaN.cellEquiv (fun i => I (Fin.castAdd l i)) fun i => c (Fin.castAdd l i) := by
  induction l with
  | zero =>
    have h₀ : DeltaN.numCells (fun i => I (Fin.natAdd k i)) = 1 := Finset.prod_empty
    have h₁ := (DeltaN.cellEquiv (fun i => I (Fin.natAdd k i))
      fun i => c (Fin.natAdd k i)).isLt.trans_eq h₀
    refine Eq.trans ?_ (congrArg₂ (fun a b => a + b * (DeltaN.cellEquiv
      (fun i => I (Fin.castAdd 0 i)) fun i => c (Fin.castAdd 0 i) : ℕ))
        (Nat.lt_one_iff.1 h₁) h₀).symm
    exact ((zero_add _).trans (one_mul _)).symm
  | succ l ih =>
    have h := ih (fun i => I i.castSucc) fun i => c i.castSucc
    have h₁ := cellEquiv_last (n := k + l) I c
    have h₂ := cellEquiv_last (fun i : Fin (l + 1) => I (Fin.natAdd k i))
      fun i => c (Fin.natAdd k i)
    have h₃ : DeltaN.numCells (fun i : Fin (l + 1) => I (Fin.natAdd k i)) =
        DeltaN.numCells (fun i : Fin l => I (Fin.natAdd k i.castSucc)) *
          (I (Fin.last (k + l))).len :=
      Fin.prod_univ_castSucc _
    refine h₁.trans (Eq.trans ?_ (congrArg₂ (fun a b => a + b * (DeltaN.cellEquiv
      (fun i => I (Fin.castAdd (l + 1) i)) fun i => c (Fin.castAdd (l + 1) i) : ℕ)) h₂ h₃).symm)
    rw [h]
    exact (by intros; ring : ∀ x L A B C : ℕ, x + L * (A + B * C) = x + L * A + B * L * C) _ _ _ _ _

/-- The cells of a grid are the pairs of cells of its two parts. -/
theorem numCells_pair (g : CubeGrid.{u} (k + l)) :
    DeltaN.numCells g.shape = DeltaN.numCells ((pairGrid k l).obj g).1.shape *
      DeltaN.numCells ((pairGrid k l).obj g).2.shape :=
  Fin.prod_univ_add _

/-- A cell as the pair of its cells in the first and in the last directions. -/
def cellPair (g : CubeGrid.{u} (k + l)) :
    Fin (DeltaN.numCells g.shape) ≃ Fin (DeltaN.numCells ((pairGrid k l).obj g).1.shape) ×
      Fin (DeltaN.numCells ((pairGrid k l).obj g).2.shape) :=
  (finCongr (numCells_pair g)).trans finProdFinEquiv.symm

/-- The pair of a cell is given by its coordinates. -/
theorem cellPair_cellEquiv (g : CubeGrid.{u} (k + l)) (c : DeltaN.Cell g.shape) :
    cellPair g (DeltaN.cellEquiv g.shape c) =
      (DeltaN.cellEquiv ((pairGrid k l).obj g).1.shape (fun i => c (Fin.castAdd l i)),
        DeltaN.cellEquiv ((pairGrid k l).obj g).2.shape (fun i => c (Fin.natAdd k i))) :=
  finProdFinEquiv.symm_apply_eq.2 (Fin.ext (cellEquiv_pair g.shape c))

/-- A cell goes to a cell exactly when both components go to the components. -/
theorem cells_map_pair_iff {g g' : CubeGrid.{u} (k + l)} (f : g ⟶ g')
    (i : Fin (DeltaN.numCells g.shape)) (i' : Fin (DeltaN.numCells g'.shape)) :
    Grid.cells.map f i = some i' ↔
      Grid.cells.map ((pairGrid k l).map f).1 (cellPair g i).1 = some (cellPair g' i').1 ∧
        Grid.cells.map ((pairGrid k l).map f).2 (cellPair g i).2 = some (cellPair g' i').2 := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv g.shape).surjective i
  obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv g'.shape).surjective i'
  rw [cellPair_cellEquiv, cellPair_cellEquiv]
  refine (DeltaN.cut_map_eq_some_iff f.1.left c c').trans ?_
  refine Iff.trans ?_ (and_congr
    (DeltaN.cut_map_eq_some_iff ((pairGrid k l).map f).1.1.left (fun i => c (Fin.castAdd l i))
      fun i => c' (Fin.castAdd l i)).symm
    (DeltaN.cut_map_eq_some_iff ((pairGrid k l).map f).2.1.left (fun i => c (Fin.natAdd k i))
      fun i => c' (Fin.natAdd k i)).symm)
  exact ⟨fun h => ⟨fun i => h (Fin.castAdd l i), fun i => h (Fin.natAdd k i)⟩,
    fun h => Fin.addCases h.1 h.2⟩

/-- The box of a cell in the first directions. -/
theorem cellLo_left (g : CubeGrid.{u} (k + l)) (i : Fin (DeltaN.numCells g.shape)) (j : Fin k) :
    ((pairGrid k l).obj g).1.cellLo (cellPair g i).1 j = g.cellLo i (Fin.castAdd l j) ∧
      ((pairGrid k l).obj g).1.cellHi (cellPair g i).1 j = g.cellHi i (Fin.castAdd l j) := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv g.shape).surjective i
  rw [cellPair_cellEquiv]
  refine ⟨congrArg (g.lo (Fin.castAdd l j)) ?_, congrArg (g.hi (Fin.castAdd l j)) ?_⟩ <;>
    exact (congrFun (Equiv.symm_apply_apply _ _) j).trans
      (congrFun (Equiv.symm_apply_apply (DeltaN.cellEquiv g.shape) c) (Fin.castAdd l j)).symm

/-- The box of a cell in the last directions. -/
theorem cellLo_right (g : CubeGrid.{u} (k + l)) (i : Fin (DeltaN.numCells g.shape)) (j : Fin l) :
    ((pairGrid k l).obj g).2.cellLo (cellPair g i).2 j = g.cellLo i (Fin.natAdd k j) ∧
      ((pairGrid k l).obj g).2.cellHi (cellPair g i).2 j = g.cellHi i (Fin.natAdd k j) := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv g.shape).surjective i
  rw [cellPair_cellEquiv]
  refine ⟨congrArg (g.lo (Fin.natAdd k j)) ?_, congrArg (g.hi (Fin.natAdd k j)) ?_⟩ <;>
    exact (congrFun (Equiv.symm_apply_apply _ _) j).trans
      (congrFun (Equiv.symm_apply_apply (DeltaN.cellEquiv g.shape) c) (Fin.natAdd k j)).symm

end FurtherNotions.Additivity.GridPairs

end
