import Canon.HigherFusion.Ribbon.BraidedTruncation
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.BicharacterLoops
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.ChainAdjoints
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridProducts

/-!
# The homotopy categories of the levels of the grid delooping

In its last direction the grid delooping is the classification diagram of the grids, so the
homotopy category of a level is the category of grids, and the operators of the first two
directions act there by restriction.  A grid of one step in both directions is its only cell, so
the truncation is equivalent to the braided category itself.

## Main definitions

* `HigherFusion.gridReading E a b`: the homotopy category of a level, read as grids.
* `HigherFusion.gridValue E`: the truncation, read in `E`.

## Main results

* `HigherFusion.isEquivalence_gridValue`: it is an equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]

variable (a b : SimplexCategory)

/-- A level of the delooping in its last direction is the classification diagram of grids. -/
def gridLevelIso : ofSimplicial.obj (isoNerve (Grid E a b)) ≅
    (firstDirection (gridDelooping E) b).obj (op a) :=
  NatIso.ofComponents (fun k => Iso.refl ((ofSimplicial.obj (isoNerve (Grid E a b))).obj k))
    fun {k l} h => by
      change nerveMap ((restrictChain (Grid E a b) (h.unop 0)).core) ≫ 𝟙 _ = 𝟙 _ ≫ nerveMap _
      rw [Category.comp_id, Category.id_comp]
      rfl

/-- The homotopy category of a level of the delooping, read as grids. -/
def gridReading : hoCat ((firstDirection (gridDelooping E) b).obj (op a)) ⥤ Grid E a b :=
  hoCat.map (gridLevelIso E a b).inv ⋙ isoNerveHoInv (Grid E a b)

variable {a b} {a' b' : SimplexCategory}

/-- An operator of the first direction acts on levels as restriction of grids. -/
theorem gridLevelIso_first (f : a' ⟶ a) :
    (firstDirection (gridDelooping E) b).map f.op ≫ (gridLevelIso E a' b).inv =
      (gridLevelIso E a b).inv ≫ ofSimplicial.map (isoNerveMap (Grid.restrict f (𝟙 b))) := by
  ext1; funext k
  rfl

/-- An operator of the second direction acts on levels as restriction of grids. -/
theorem gridLevelIso_second (g : b' ⟶ b) :
    (secondDirection (gridDelooping E) a).map g.op ≫ (gridLevelIso E a b').inv =
      (gridLevelIso E a b).inv ≫ ofSimplicial.map (isoNerveMap (Grid.restrict (𝟙 a) g)) := by
  ext1; funext k
  rfl

/-- Reading after an operator of the first direction is restriction of what is read. -/
theorem gridReading_first (f : a' ⟶ a) :
    hoCat.map ((firstDirection (gridDelooping E) b).map f.op) ⋙ gridReading E a' b =
      gridReading E a b ⋙ Grid.restrict f (𝟙 b) := by
  rw [gridReading, gridReading, ← Functor.assoc, ← hoCat.map_comp, gridLevelIso_first,
    hoCat.map_comp, Functor.assoc, hoCat_map_comp_isoNerveHoInv, Functor.assoc]

/-- Reading after an operator of the second direction is restriction of what is read. -/
theorem gridReading_second (g : b' ⟶ b) :
    hoCat.map ((secondDirection (gridDelooping E) a).map g.op) ⋙ gridReading E a b' =
      gridReading E a b ⋙ Grid.restrict (𝟙 a) g :=
  (Functor.assoc _ _ _).symm.trans ((congrArg (· ⋙ isoNerveHoInv _)
    (((hoCat.map_comp _ _).symm.trans (congrArg hoCat.map (gridLevelIso_second E g))).trans
      (hoCat.map_comp _ _))).trans ((Functor.assoc _ _ _).trans
        ((congrArg (_ ⋙ ·) (hoCat_map_comp_isoNerveHoInv _)).trans (Functor.assoc _ _ _).symm)))

/-- The truncation of the delooping, read in `E` by the object over the only cell. -/
def gridValue : BraidedTruncation (gridDelooping E) ⥤ E :=
  gridReading E ⦋1⦌ ⦋1⦌ ⋙ Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))

/-- **The truncation of the grid delooping is equivalent to the braided category.** -/
instance isEquivalence_gridValue : (gridValue E).IsEquivalence :=
  letI := rowMonoidal E ⦋1⦌
  have := isEquivalence_eval_step (Chain E ⦋1⦌)
  have := isEquivalence_eval_step E
  have : (hoCat.map (gridLevelIso E ⦋1⦌ ⦋1⦌).inv).IsEquivalence :=
    isEquivalence_hoCat_map_of_isIso _
  inferInstanceAs (Functor.IsEquivalence
    ((hoCat.map (gridLevelIso E ⦋1⦌ ⦋1⦌).inv ⋙ isoNerveHoInv _) ⋙
      Chain.eval (Chain E ⦋1⦌) (Fin.zero_le (1 : Fin 2)) ⋙
        Chain.eval E (Fin.zero_le (1 : Fin 2))))

end HigherFusion

end
