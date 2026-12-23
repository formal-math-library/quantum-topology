import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.GridSplitCubes
import Canon.Lemmas.FurtherTheory.DefectTriples.CoCartesianPairs
import Canon.Lemmas.FurtherTheory.DefectTriples.GridRestriction
import Canon.Lemmas.FurtherNotions.Additivity.Proofs.GridPairs

/-!
# The cubes of a grid are products of cubes

The family of the boxes of a grid in the `(k + l)`-cube is the product of the families of boxes of
its grids in the first `k` and in the last `l` directions.

## Main results

* `FurtherNotions.Additivity.GridPairCubes.gridPairMap_cubesProduct`.
* `FurtherNotions.Additivity.GridPairCubes.gridPairMap_cells`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat FactorizationHomology ChainFactorization FurtherTheory FurtherTheory.CubePairs
open FieldTheoryResults.DefectTriple

noncomputable section

namespace FurtherNotions.Additivity.GridPairCubes

open GridPairs

variable {k l : ℕ}

variable (k l) in
/-- Products of the boxes of two grids. -/
def pairCubes : CubeGrid.{u} k × CubeGrid.{u} l ⥤ FrFam.{u} (k + l) where
  obj p := pairFam (k + l) (CubeGrid.cubes p.1) (CubeGrid.cubes p.2)
  map f := pairHom rfl (CubeGrid.cubesMap f.1) (CubeGrid.isRectilinear_cubesMap f.1)
    (CubeGrid.cubesMap f.2) (CubeGrid.isRectilinear_cubesMap f.2)
  map_id p := by
    refine Eq.trans ?_ (pairHom_id rfl (CubeGrid.cubes p.1) (CubeGrid.cubes p.2)
      (CubeGrid.cubesMap_id p.1 ▸ CubeGrid.isRectilinear_cubesMap (𝟙 p.1))
      (CubeGrid.cubesMap_id p.2 ▸ CubeGrid.isRectilinear_cubesMap (𝟙 p.2)))
    congr 1
    · exact CubeGrid.cubesMap_id p.1
    · exact CubeGrid.cubesMap_id p.2
  map_comp f g := by
    refine Eq.trans ?_ (pairHom_comp rfl (CubeGrid.cubesMap f.1) (CubeGrid.cubesMap g.1)
      (CubeGrid.isRectilinear_cubesMap f.1) (CubeGrid.isRectilinear_cubesMap g.1)
      (CubeGrid.cubesMap_comp f.1 g.1 ▸ CubeGrid.isRectilinear_cubesMap (f.1 ≫ g.1))
      (CubeGrid.cubesMap f.2) (CubeGrid.cubesMap g.2)
      (CubeGrid.isRectilinear_cubesMap f.2) (CubeGrid.isRectilinear_cubesMap g.2)
      (CubeGrid.cubesMap_comp f.2 g.2 ▸ CubeGrid.isRectilinear_cubesMap (f.2 ≫ g.2)))
    congr 1
    · exact CubeGrid.cubesMap_comp f.1 g.1
    · exact CubeGrid.cubesMap_comp f.2 g.2

/-- The product of two single rectilinear cubes. -/
theorem pairPieceEmb_ofRect (σ : RectMap k) (ρ : RectMap l) :
    pairPieceEmb rfl (Emb1.ofRect σ) (Emb1.isRect_ofRect σ) (Emb1.ofRect ρ) (Emb1.isRect_ofRect ρ) =
      (Emb1.ofRect (joinRect rfl σ ρ) : Emb1 (Sum.inl 1 : Piece (k + l)) (Sum.inl 1)) := by
  refine Emb1.eq_of_isRect_of_map_eq (isRect_pairPieceEmb rfl _ _ _ _) (Emb1.isRect_ofRect _)
    (ContinuousMap.ext fun p => ?_)
  have hσ : ∀ c : Fin 1, rectPart (Emb1.ofRect σ) (Emb1.isRect_ofRect σ) c = σ := fun c =>
    Subtype.ext (rectCoeffs_eq (Emb1.ofRect σ) (Emb1.isRect_ofRect σ) (c := c) (c' := c)
      (ρ := σ) fun _ => rfl).2
  have hρ : ∀ c : Fin 1, rectPart (Emb1.ofRect ρ) (Emb1.isRect_ofRect ρ) c = ρ := fun c =>
    Subtype.ext (rectCoeffs_eq (Emb1.ofRect ρ) (Emb1.isRect_ofRect ρ) (c := c) (c' := c)
      (ρ := ρ) fun _ => rfl).2
  refine Prod.ext (Subsingleton.elim (α := Fin 1) _ _) ?_
  exact congrArg₂ (fun a b => (joinRect rfl a b : RectMap (k + l)).apply p.2) (hσ _) (hρ _)

/-- Products with equal embeddings are equal. -/
theorem pairPieceEmb_congr {P P' : Piece k} {Q Q' : Piece l} {e e' : Emb1 P P'} (h : e = e')
    {f f' : Emb1 Q Q'} (h' : f = f') (he : e.IsRect) (he' : e'.IsRect) (hf : f.IsRect)
    (hf' : f'.IsRect) :
    (pairPieceEmb rfl e he f hf : Emb1 (pairPiece (k + l) P Q) _) =
      pairPieceEmb rfl e' he' f' hf' := by
  subst h h'
  rfl

/-- The map describing a box in a box is the product of those in the first and in the last
directions. -/
theorem rel_pair {g g' : CubeGrid.{u} (k + l)} (f : g ⟶ g') {i : Fin (DeltaN.numCells g.shape)}
    {i' : Fin (DeltaN.numCells g'.shape)} (h : Grid.cells.map f i = some i') :
    RectMap.rel (g.cellLo i) (g.cellHi i) (g'.cellLo i') (g'.cellHi i') =
      joinRect rfl
        (RectMap.rel (((pairGrid k l).obj g).1.cellLo (cellPair g i).1)
          (((pairGrid k l).obj g).1.cellHi (cellPair g i).1)
          (((pairGrid k l).obj g').1.cellLo (cellPair g' i').1)
          (((pairGrid k l).obj g').1.cellHi (cellPair g' i').1))
        (RectMap.rel (((pairGrid k l).obj g).2.cellLo (cellPair g i).2)
          (((pairGrid k l).obj g).2.cellHi (cellPair g i).2)
          (((pairGrid k l).obj g').2.cellLo (cellPair g' i').2)
          (((pairGrid k l).obj g').2.cellHi (cellPair g' i').2)) := by
  obtain ⟨h₁, h₂⟩ := (cells_map_pair_iff f i i').1 h
  have c := CubeGrid.rel_cond f h
  have c₁ := CubeGrid.rel_cond ((pairGrid k l).map f).1 h₁
  have c₂ := CubeGrid.rel_cond ((pairGrid k l).map f).2 h₂
  refine RectMap.ext (funext fun j => ?_) (funext fun j => ?_)
  · induction j using Fin.addCases with
    | left j =>
      refine (RectMap.rel_scale c _).trans (Eq.symm ((Fin.append_left _ _ j).trans
        ((RectMap.rel_scale c₁ j).trans ?_)))
      simp only [(cellLo_left g i j).1, (cellLo_left g i j).2, (cellLo_left g' i' j).1,
        (cellLo_left g' i' j).2]
    | right j =>
      refine (RectMap.rel_scale c _).trans (Eq.symm ((Fin.append_right _ _ j).trans
        ((RectMap.rel_scale c₂ j).trans ?_)))
      simp only [(cellLo_right g i j).1, (cellLo_right g i j).2, (cellLo_right g' i' j).1,
        (cellLo_right g' i' j).2]
  · induction j using Fin.addCases with
    | left j =>
      refine (RectMap.rel_shift c _).trans (Eq.symm ((Fin.append_left _ _ j).trans
        ((RectMap.rel_shift c₁ j).trans ?_)))
      simp only [(cellLo_left g i j).1, (cellLo_left g i j).2, (cellLo_left g' i' j).1,
        (cellLo_left g' i' j).2]
    | right j =>
      refine (RectMap.rel_shift c _).trans (Eq.symm ((Fin.append_right _ _ j).trans
        ((RectMap.rel_shift c₂ j).trans ?_)))
      simp only [(cellLo_right g i j).1, (cellLo_right g i j).2, (cellLo_right g' i' j).1,
        (cellLo_right g' i' j).2]

/-- The cells of a morphism of grids through the smash product of those of its components. -/
theorem pairIndex_pair {g g' : CubeGrid.{u} (k + l)} (f : g ⟶ g')
    (i : Fin (DeltaN.numCells g.shape)) :
    pairIndex (CubeGrid.cubesMap ((pairGrid k l).map f).1)
        (CubeGrid.cubesMap ((pairGrid k l).map f).2) (Fin.cast (numCells_pair g) i) =
      (Grid.cells.map f i).map (Fin.cast (numCells_pair g')) := by
  let γ : ((pairGrid k l).obj g).1 ⟶ ((pairGrid k l).obj g').1 := ((pairGrid k l).map f).1
  let δ : ((pairGrid k l).obj g).2 ⟶ ((pairGrid k l).obj g').2 := ((pairGrid k l).map f).2
  have hγ : ∀ a, ((CubeGrid.cubesMap γ).1 a).index = Grid.cells.map γ a := fun a =>
    FrFam.Slot.index_ofOption (Y := CubeGrid.cubes ((pairGrid k l).obj g').1) _ _
      fun _ _ => Option.some_ne_none _
  have hδ : ∀ a, ((CubeGrid.cubesMap δ).1 a).index = Grid.cells.map δ a := fun a =>
    FrFam.Slot.index_ofOption (Y := CubeGrid.cubes ((pairGrid k l).obj g').2) _ _
      fun _ _ => Option.some_ne_none _
  change (((CubeGrid.cubesMap γ).1 (cellPair g i).1).index).bind (fun x =>
    ((CubeGrid.cubesMap δ).1 (cellPair g i).2).index.map fun y => finProdFinEquiv (x, y)) = _
  rw [hγ, hδ]
  cases h : Grid.cells.map f i with
  | some i' =>
    obtain ⟨h₁, h₂⟩ := (cells_map_pair_iff f i i').1 h
    exact (congrArg₂ (fun (a : Option (Fin _)) (b : Option (Fin _)) =>
        a.bind fun x => b.map fun y => finProdFinEquiv (x, y))
      (h₁ : Grid.cells.map γ (cellPair g i).1 = _)
      (h₂ : Grid.cells.map δ (cellPair g i).2 = _)).trans
      (congrArg some (finProdFinEquiv.apply_symm_apply (Fin.cast (numCells_pair g') i')))
  | none =>
    cases h₁ : Grid.cells.map γ (cellPair g i).1 with
    | none => rfl
    | some a =>
      cases h₂ : Grid.cells.map δ (cellPair g i).2 with
      | none => rfl
      | some b =>
        have e := Equiv.apply_symm_apply (cellPair g') (a, b)
        exact absurd ((cells_map_pair_iff f i ((cellPair g').symm (a, b))).2
          ⟨h₁.trans (congrArg some (congrArg Prod.fst e).symm),
            h₂.trans (congrArg some (congrArg Prod.snd e).symm)⟩) (by rw [h]; exact nofun)

/-- The box of a grid in another, as the embedding of one cube in one. -/
theorem cubesMap_eq {n : ℕ} {g g' : CubeGrid.{u} n} (γ : g ⟶ g')
    {i : Fin (DeltaN.numCells g.shape)} {j : Fin (DeltaN.numCells g'.shape)}
    (h : ((CubeGrid.cubesMap γ).1 i).index = some j) :
    (CubeGrid.cubesMap γ).1 i = Sum.inr ⟨j, CubeGrid.boxEmb g g' i j⟩ := by
  have hi : Grid.cells.map γ i = some j :=
    (FrFam.Slot.index_ofOption (Y := CubeGrid.cubes g') _ _
      fun _ _ => Option.some_ne_none _).symm.trans h
  change FrFam.Slot.ofOption (Y := CubeGrid.cubes g') (Grid.cells.map γ i) _ = _
  rw [hi]
  exact FrFam.Slot.ofOption_some_of_eq_some (Y := CubeGrid.cubes g') rfl

/-- Splitting a grid and taking products gives its family of boxes. -/
theorem pairGrid_pairCubes : pairGrid.{u} k l ⋙ pairCubes k l = CubeGrid.toCubes (k + l) := by
  refine (CategoryTheory.Functor.ext
    (fun g => congrArg (singles (k + l)) (numCells_pair g)) fun g g' f => ?_).symm
  let γ : ((pairGrid k l).obj g).1 ⟶ ((pairGrid k l).obj g').1 := ((pairGrid k l).map f).1
  let δ : ((pairGrid k l).obj g).2 ⟶ ((pairGrid k l).obj g').2 := ((pairGrid k l).map f).2
  refine eq_conj_of_renumber (numCells_pair g) (numCells_pair g') _ _
    (Grid.cells.map f) (pairIndex (CubeGrid.cubesMap γ) (CubeGrid.cubesMap δ))
    (fun i i' => RectMap.rel (g.cellLo i) (g.cellHi i) (g'.cellLo i') (g'.cellHi i'))
    (fun z z' => joinRect rfl
      (RectMap.rel (((pairGrid k l).obj g).1.cellLo (finProdFinEquiv.symm z).1)
        (((pairGrid k l).obj g).1.cellHi (finProdFinEquiv.symm z).1)
        (((pairGrid k l).obj g').1.cellLo (finProdFinEquiv.symm z').1)
        (((pairGrid k l).obj g').1.cellHi (finProdFinEquiv.symm z').1))
      (RectMap.rel (((pairGrid k l).obj g).2.cellLo (finProdFinEquiv.symm z).2)
        (((pairGrid k l).obj g).2.cellHi (finProdFinEquiv.symm z).2)
        (((pairGrid k l).obj g').2.cellLo (finProdFinEquiv.symm z').2)
        (((pairGrid k l).obj g').2.cellHi (finProdFinEquiv.symm z').2)))
    (fun _ => rfl) (fun z => ?_) (pairIndex_pair f) fun i i' h => rel_pair f h
  refine ofOption_congr _ fun z' hz => ?_
  obtain ⟨hx, hy⟩ := pairIndex_eq_some hz
  refine (pairData_eq rfl (CubeGrid.isRectilinear_cubesMap γ) (CubeGrid.isRectilinear_cubesMap δ)
    hx hy).trans (congrArg some ?_)
  exact (pairPieceEmb_congr (slotEmb_eq hx (cubesMap_eq γ hx)) (slotEmb_eq hy (cubesMap_eq δ hy)) _
    (Emb1.isRect_ofRect _) _ (Emb1.isRect_ofRect _)).trans (pairPieceEmb_ofRect _ _)

/-- The product of the boxes of grids is given by the products of families. -/
theorem toCubeFamilies_cubesProduct_ι :
    (CubeGrid.toCubeFamilies k ⊗ₘ CubeGrid.toCubeFamilies l) ≫ cubesProduct rfl ≫
        (cubeFamilies (k + l)).ι =
      (nerveProdIso (CubeGrid.{u} k) (CubeGrid.{u} l)).inv ≫ nerveMap (pairCubes k l) ≫
        FrOp.ofNerve (k + l) := by
  ext Δ ⟨x, y⟩
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d' e
  refine (TopCat.toSSetObjEquiv _ d').injective (ContinuousMap.ext fun t => ?_)
  rfl

/-- **The boxes of grids through products.** -/
theorem gridPairMap_cubesProduct :
    gridPairMap.{u} k l ≫ (CubeGrid.toCubeFamilies k ⊗ₘ CubeGrid.toCubeFamilies l) ≫
        cubesProduct rfl = CubeGrid.toCubeFamilies (k + l) := by
  rw [← cancel_mono (cubeFamilies.{u} (k + l)).ι, Category.assoc, Category.assoc,
    toCubeFamilies_cubesProduct_ι, gridPairMap, Category.assoc, Iso.hom_inv_id_assoc,
    CubeGrid.toCubeFamilies, Subcomplex.lift_ι, ← pairGrid_pairCubes]
  rfl

/-- The cells of a grid are the smash product of the cells of its two parts. -/
theorem gridPairMap_cells :
    gridPairMap.{u} k l ≫ smashProj (nerveMap Grid.cells) (nerveMap Grid.cells) =
      nerveMap Grid.cells := by
  have h : (CubeGrid.toCubeFamilies.{u} k ⊗ₘ CubeGrid.toCubeFamilies.{u} l) ≫
      smashProj (cubeFamilies.proj k) (cubeFamilies.proj l) =
        smashProj (nerveMap Grid.cells) (nerveMap Grid.cells) := by
    rw [← toCubeFamilies_proj, ← toCubeFamilies_proj]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (tensorHom_comp_tensorHom _ _ _ _))
  rw [← h, ← cubesProduct_comp_proj rfl, reassoc_of% gridPairMap_cubesProduct.{u} (k := k) (l := l),
    toCubeFamilies_proj]

end FurtherNotions.Additivity.GridPairCubes

end
