import Canon.Lemmas.Bordism.Higher.Looped.Functors
import Canon.Lemmas.FurtherNotions.BordismComparison.Ends

/-!
# The fibres of an arrow over its intervals

The fibre of an arrow of the looped bordisms over the midpoint of its first interval is the fibre of
its source, and that over the midpoint of its last interval is the fibre of its target.

## Main results

* `FurtherNotions.BordismComparison.total_source_inter_midpoint`
* `FurtherNotions.BordismComparison.total_target_inter_midpoint`
* `FurtherNotions.BordismComparison.isEmbeddedClosedManifold_arrowCell_iff`
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace HigherBord

namespace FurtherNotions.BordismComparison

variable {k l : ℕ}

/-- The cell of the space of bordisms under a vertex of the looped bordisms. -/
noncomputable abbrev cell {K : Fin 1 → SimplexCategory} (x : ((LoopedBord k l).obj (op K)) _⦋0⦌) :
    (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).obj (op (loopIndex l K))) _⦋0⦌ :=
  (iteratedLooping.toCell l _ _ K).app (op ⦋0⦌) x

/-- The fibre over the midpoint of the first interval of the image of a vertex under a structure map
is the fibre over the midpoint of the interval that the map selects first. -/
theorem total_cell_map_inter_midpoint {K K' : Fin 1 → SimplexCategory} (f : K ⟶ K')
    (x : ((LoopedBord k l).obj (op K')) _⦋0⦌)
    (j : Fin ((loopIndex l K' (Fin.addNat 0 l)).len + 1))
    (hj : (j : ℕ) = (f 0).toOrderHom 0) :
    PBordGamma.total (cell (((LoopedBord k l).map f.op).app (op ⦋0⦌) x)) 0 ∩
        {y | y.2.1 (Fin.addNat 0 l) =
          PBordGamma.midpoint (cell (((LoopedBord k l).map f.op).app (op ⦋0⦌) x))
            (Fin.addNat 0 l) 0} =
      PBordGamma.total (cell x) 0 ∩
        {y | y.2.1 (Fin.addNat 0 l) = PBordGamma.midpoint (cell x) (Fin.addNat 0 l) j} := by
  have hlt : ∀ i : Fin (1 + l), i ≠ Fin.addNat 0 l → (i : ℕ) < l := fun i hi => by
    have h1 := i.isLt
    have h2 : (i : ℕ) ≠ l := fun h => hi (Fin.ext (by simp [h]))
    omega
  have h : cell (((LoopedBord k l).map f.op).app (op ⦋0⦌) x) =
      (((PBordGamma (1 + k) (1 + l)).obj (1 : ℕ)).map (loopIndexMap l f).op).app (op ⦋0⦌)
        (cell x) :=
    congrArg (fun t => t.app (op ⦋0⦌) x) (toCell_naturality l _ _ f)
  rw [h]
  refine (total_map_inter_midpoint (loopIndexMap l f).op (cell x)
    (fun i hi => (PBordGamma.loopIndexMap_of_lt f i (hlt i hi)).1)
    (fun i hi => (PBordGamma.loopIndexMap_of_lt f i (hlt i hi)).2)).trans ?_
  have h0 : (loopIndexMap l f (Fin.addNat 0 l)).toOrderHom 0 = j :=
    Fin.ext ((val_loopIndexMap_addNat l f 0 0 0 rfl).trans hj.symm)
  exact congrArg (fun j => PBordGamma.total (cell x) 0 ∩
    {y | y.2.1 (Fin.addNat 0 l) = PBordGamma.midpoint (cell x) (Fin.addNat 0 l) j}) h0

variable {x : (LoopedBord k l).Obj} {a : ((LoopedBord k l).zeroSlice _⦋1⦌) _⦋0⦌}

/-- The fibre of an arrow over the midpoint of its first interval is the fibre of its source. -/
theorem total_source_inter_midpoint (hs : edgeSource _ a = objZero _ x) :
    PBordGamma.total (LoopedBord.objCell x) 0 ∩
        {y | y.2.1 (Fin.addNat 0 l) =
          PBordGamma.midpoint (LoopedBord.objCell x) (Fin.addNat 0 l) 0} =
      PBordGamma.total (LoopedBord.arrowCell a) 0 ∩
        {y | y.2.1 (Fin.addNat 0 l) =
          PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 l) 0} := by
  refine (total_cell_map_inter_midpoint (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))
    x 0 rfl).symm.trans (Eq.trans ?_ (total_cell_map_inter_midpoint ((consFunctor 0).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 (zeroIndex 0)) :
        ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
          (⦋1⦌, zeroIndex 0))) a 0 rfl))
  exact congrArg (fun z => PBordGamma.total (cell z) 0 ∩
    {y | y.2.1 (Fin.addNat 0 l) = PBordGamma.midpoint (cell z) (Fin.addNat 0 l) 0}) hs.symm

/-- The fibre of an arrow over the midpoint of its last interval is the fibre of its target. -/
theorem total_target_inter_midpoint (ht : edgeTarget _ a = objZero _ x) :
    PBordGamma.total (LoopedBord.objCell x) 0 ∩
        {y | y.2.1 (Fin.addNat 0 l) =
          PBordGamma.midpoint (LoopedBord.objCell x) (Fin.addNat 0 l) 0} =
      PBordGamma.total (LoopedBord.arrowCell a) 0 ∩
        {y | y.2.1 (Fin.addNat 0 l) =
          PBordGamma.midpoint (LoopedBord.arrowCell a) (Fin.addNat 0 l) (Fin.last _)} := by
  refine (total_cell_map_inter_midpoint (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))
    x 0 rfl).symm.trans (Eq.trans ?_ (total_cell_map_inter_midpoint ((consFunctor 0).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 (zeroIndex 0)) :
        ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
          (⦋1⦌, zeroIndex 0))) a (Fin.last _) ?_))
  · exact congrArg (fun z => PBordGamma.total (cell z) 0 ∩
      {y | y.2.1 (Fin.addNat 0 l) = PBordGamma.midpoint (cell z) (Fin.addNat 0 l) 0}) ht.symm
  · exact congrArg SimplexCategory.len
      (loopIndex_addNat l ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) 0)

/-- What is embedded in the source of an arrow is embedded in the arrow, over the midpoint of its
first interval. -/
theorem isEmbeddedClosedManifold_arrowCell_iff (hs : edgeSource _ a = objZero _ x)
    {M : Unoriented.BordismB.ClosedManifold k} {j : M.carrier → TotalInf (1 + l) 0} :
    PBordGamma.IsEmbeddedClosedManifold (LoopedBord.arrowCell a) M j ↔
      PBordGamma.IsEmbeddedClosedManifold (LoopedBord.objCell x) M j := by
  unfold PBordGamma.IsEmbeddedClosedManifold
  rw [total_source_inter_midpoint hs]

end FurtherNotions.BordismComparison
