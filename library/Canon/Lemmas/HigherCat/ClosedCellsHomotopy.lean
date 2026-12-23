/-
Equivalent field theories have isomorphic values at closed cells.
-/
import Canon.HigherCat.ClosedCellsValue
import Canon.Lemmas.BraidedDualizability.FramedMonodromy.LoopEquivalence
import Canon.Lemmas.Checks.FunctorSpace.Complete
import Canon.Lemmas.Checks.HigherCat.ClosedValues
import Canon.Lemmas.FurtherTheory.BordismLooping.StrictModels

/-!
# Values of equivalent field theories at closed cells

The values of a field theory at closed cells, with the bordisms between them, form a functor.  Field
theories that are equivalent as symmetric monoidal functors to a complete target lie in one path
component, so their strict models are homotopic, and homotopic maps give isomorphic functors.

* `Supplements.nonempty_hoCat_map_closedCellsValue_iso`: equivalent theories have isomorphic
  values, naturally.
* `Supplements.nonempty_closedCellsMap_comp_closedCellsValue_iso`: the same for a restriction.
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace FurtherTheory

namespace Supplements

variable {k : ℕ} {F F' A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + k)}

/-- Homotopic maps of functors out of `Γ` give isomorphic functors on closed cells. -/
theorem nonempty_hoCat_map_closedCellsMap_iso (hA : ∀ m, IsNFoldSegal (A.obj m))
    (β : F ⟶ pathGamma A) :
    Nonempty (hoCat.map (closedCellsMap k (n := 1) (β ≫ pathGamma.ev A 0)) ≅
      hoCat.map (closedCellsMap k (n := 1) (β ≫ pathGamma.ev A 1))) := by
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K) := fun m K =>
    (hA m).1.kanComplex_obj ⟨0, by omega⟩ K.unop
  let L := hoCat.map (closedCellsMap k (n := 1) (constPath A))
  have : L.IsEquivalence := BraidedDualizability.FFT.isEquivalence_hoCatMap _
    (isWeakEquivalence_closedCellsMap_app k _ kA (fun m K => @kanComplex_pathSpace _ (kA m K))
      fun m K => isWeakEquivalence_pathSpace_const _)
    (fun K => kanComplex_closedCells_obj k _ kA K)
    (fun K => kanComplex_closedCells_obj k _ (fun m K => @kanComplex_pathSpace _ (kA m K)) K)
    (BraidedDualizability.FFT.isSegalSpace_zeroSlice_of_isNFoldSegal
      (Checks.ClosedValues.isNFoldSegal_closedCells hA))
  have h : ∀ i, L ⋙ hoCat.map (closedCellsMap k (n := 1) (pathGamma.ev A i)) = 𝟭 _ := fun i => by
    rw [← hoCat.map_comp, ← closedCellsMap_comp, constPath_ev, closedCellsMap_id, hoCat.map_id]
  rw [closedCellsMap_comp, closedCellsMap_comp, hoCat.map_comp, hoCat.map_comp]
  exact ⟨Functor.isoWhiskerLeft _ (((Functor.whiskeringLeft _ _ _).obj L).preimageIso
    (eqToIso ((h 0).trans (h 1).symm)))⟩

/-- Equivalent field theories with values in a complete target have isomorphic values at closed
cells, naturally. -/
theorem nonempty_hoCat_map_closedCellsValue_iso (hA : ∀ m, IsCompleteNFoldSegal (A.obj m))
    {Z Z' : (symmMonoidalFun F A).Obj} (h : IsEquivalentObj (symmMonoidalFun F A) Z Z') :
    Nonempty (hoCat.map (@symmMonoidalFun.closedCellsValue k 1 F A Z) ≅
      hoCat.map (@symmMonoidalFun.closedCellsValue k 1 F A Z')) := by
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K) := fun m K =>
    (hA m).2.1 K.unop
  obtain ⟨β, h₀, h₁⟩ := exists_homotopy_strictify kA
    ((FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal
      (Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun F hA) _ _).1 h)
  have hR : ∀ m, IsNFoldSegal ((symmMonoidalFun.resolution A).obj m) := fun m =>
    (FusionLoops.HigherCat.isNFoldSegal_iff_of_levelwise ((symmMonoidalFun.resolutionUnit A).app m)
      (kA m) (fun _ => inferInstance)
      fun M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A m M).1 (hA m).1
  obtain ⟨i⟩ := nonempty_hoCat_map_closedCellsMap_iso hR β
  rw [h₀, h₁] at i
  exact ⟨i⟩

/-- Let the restriction of a field theory `Z` along `ι` be equivalent to `Z'`.  Then the values of
`Z` at the images of closed cells are those of `Z'`, naturally. -/
theorem nonempty_closedCellsMap_comp_closedCellsValue_iso
    (hA : ∀ m, IsCompleteNFoldSegal (A.obj m)) (ι : F' ⟶ F) {Z : (symmMonoidalFun F A).Obj}
    {Z' : (symmMonoidalFun F' A).Obj}
    (h : IsEquivalentObj (symmMonoidalFun F' A) (objMap (symmMonoidalFun.precomp ι A) Z) Z') :
    Nonempty (hoCat.map (closedCellsMap k (n := 1) ι) ⋙
        hoCat.map (symmMonoidalFun.closedCellsValue k (n := 1) Z) ≅
      hoCat.map (symmMonoidalFun.closedCellsValue k (n := 1) Z')) := by
  obtain ⟨i⟩ := nonempty_hoCat_map_closedCellsValue_iso (k := k) hA h
  refine ⟨eqToIso ?_ ≪≫ i⟩
  rw [← hoCat.map_comp]
  exact congrArg hoCat.map (symmMonoidalFun.closedCellsMap_strictify_precomp k ι Z).symm

end Supplements
