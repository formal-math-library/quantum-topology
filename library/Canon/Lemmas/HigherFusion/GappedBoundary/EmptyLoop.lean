import Canon.HigherFusion.GappedBoundary.Truncation
import Canon.Lemmas.Bordism.Higher.EmptyPart
import Canon.Lemmas.HigherCat.LoopParts

/-!
# Empty objects of the bordisms of dimensions one to three

On an object of the bordisms of dimensions one to three whose cell has no points all maps of
Segal's category `Γ` agree: the two paths of such an object run through empty bordisms.

## Main results

* `HigherFusion.map_framedBordLoop_eq_of_empty`: the statement.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion

universe u

/-- On a tuple of empty bordisms all maps of `Γ` agree. -/
theorem map_framedBordThree_eq_of_empty {m m' : SegalGamma} (f g : m ⟶ m')
    {K : (Fin 3 → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((framedBordThree.{u}).obj m).obj K).obj L) (hp : ∀ β, p.down.1.2 β = ∅) :
    (((framedBordThree.{u}).map f).app K).app L p =
      (((framedBordThree.{u}).map g).app K).app L p := by
  refine congrArg ULift.up (Subtype.ext (Prod.ext rfl (funext fun j => ?_)))
  have h : ∀ e : m ⟶ m', (StableStrTuple.gamma e.hom.toFun p.down).1.2 j = ∅ := fun e =>
    Set.iUnion_eq_empty.2 fun β => Set.iUnion_eq_empty.2 fun _ => hp β
  exact (h f).trans (h g).symm

/-- On an object whose cell has no points all maps of `Γ` agree. -/
theorem map_framedBordLoop_eq_of_empty {m m' : SegalGamma} (f g : m ⟶ m')
    (x : ((framedBordLoop.{u}).obj m).Obj)
    (hx : ∀ β, ((iteratedLooping.toCell 1 ((framedBordThree.{u}).obj m)
      (gammaBase framedBordThree.{u} emptyBordBase m) (zeroIndex 2)).app (op ⦋0⦌) x).down.1.2 β = ∅) :
    objMap ((framedBordLoop.{u}).map f) x = objMap ((framedBordLoop.{u}).map g) x := by
  obtain ⟨c, s, hc, -, hs, h⟩ := exists_homSpace_parts ((framedBordThree.{u}).obj m)
    (gammaBase framedBordThree.{u} emptyBordBase m) (zeroIndex 2) x
  refine h (framedBordThree.{u}.map f) (framedBordThree.{u}.map g) (objMap_map_gammaBase _ _ f)
    (objMap_map_gammaBase _ _ g) (map_framedBordThree_eq_of_empty f g c fun β => ?_) fun j =>
      map_framedBordThree_eq_of_empty f g (s j) fun β => ?_
  · subst hc
    exact hx β
  · refine StableStrTuple.eq_empty_of_spatial (i := 0) rfl (s j).down
      (fun _ _ i' hi' => absurd hi' (Fin.not_lt_zero i')) _
      ((congrArg (fun t => t.down.1.2 β) (hs j)).trans ?_)
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨β', -⟩ := Set.mem_iUnion.1 (show _ ∧ _ from hz).1
    exact β'.elim0

end HigherFusion
