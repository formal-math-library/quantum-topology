import Canon.Lemmas.InfinityCat.ModuleUnit.MarkedMaps
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveCube
import Canon.Lemmas.InfinityCat.ModuleUnit.UnitSection

/-!
# The cube under the retraction to the second variable

As pointed sets, forgetting a point promoted from the first marked one splits along adding a
further point, which is either forgotten or merged into the promoted one.  The cube of this
splitting starts at the square of forgetting the promoted point along the minimum of two
coordinates and ends at the square of a promoted point going back to the first marked one,
followed by forgetting the marked point.

## Main definitions and results

* `InfinityCat.retractionCube` with its faces.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace MarkedFin

/-- Forgetting the promoted point, as pointed sets. -/
def promotedForget :
    promote.{u} ⋙ collapse ⟶ relabel NMarked.keepSnd ⋙ collapse :=
  Functor.whiskerRight forgetPromoted collapse

/-- A further point after the promotion, as pointed sets. -/
def promotedIncl : promote.{u} ⋙ collapse ⟶ (promote ⋙ addPoint) ⋙ collapse :=
  Functor.whiskerRight (Functor.whiskerLeft promote inclPoint) collapse

/-- The further point forgotten, as pointed sets. -/
def promotedDrop : (promote.{u} ⋙ addPoint) ⋙ collapse ⟶ promote ⋙ collapse :=
  Functor.whiskerRight (Functor.whiskerLeft promote forgetAdded) collapse

/-- The further point merged into the promoted one, as pointed sets. -/
def promotedMerge : (promote.{u} ⋙ addPoint) ⋙ collapse ⟶ promote ⋙ collapse where
  app x := (Fin.lastCases (some (Fin.last x.card)) some : Fin (x.card + 2) → Option (Fin (x.card + 1)))
  naturality x y f := funext fun (i : Fin (x.card + 2)) => by
    change ((MarkedPos.promoteMap (fun k => (MarkedPos.promoteMap f k).relabel asSecondIndex) i).elem?).bind
        (Fin.lastCases (some (Fin.last y.card)) some) =
      ((Fin.lastCases (some (Fin.last x.card)) some i : Option (Fin (x.card + 1)))).bind
        (fun k => (MarkedPos.promoteMap f k).elem?)
    induction i using Fin.lastCases with
    | last => simp [MarkedPos.promoteMap, MarkedPos.elem?]
    | cast i =>
      induction i using Fin.lastCases with
      | last => simp [MarkedPos.promoteMap, MarkedPos.elem?, MarkedPos.promote, MarkedPos.relabel]
      | cast j =>
        rcases h : f j with _ | a | l
        · simp [MarkedPos.promoteMap, MarkedPos.elem?, MarkedPos.promote, MarkedPos.relabel, h]
        · fin_cases a <;> simp [MarkedPos.promoteMap, MarkedPos.elem?, MarkedPos.promote,
            MarkedPos.relabel, asSecondIndex, h]
        · simp [MarkedPos.promoteMap, MarkedPos.elem?, MarkedPos.promote, MarkedPos.relabel, h]

/-- The further point is a section of forgetting it. -/
theorem promotedIncl_drop : promotedIncl.{u} ≫ promotedDrop = 𝟙 _ := by
  rw [promotedIncl, promotedDrop, ← Functor.whiskerRight_comp, ← Functor.whiskerLeft_comp,
    inclPoint_forgetAdded]
  exact NatTrans.ext (funext fun x => collapse.map_id _)

/-- The further point is a section of merging it. -/
theorem promotedIncl_merge : promotedIncl.{u} ≫ promotedMerge = 𝟙 _ := by
  refine NatTrans.ext (funext fun x => funext fun (i : Fin (x.card + 1)) => ?_)
  change ((MarkedPos.elem (ι := Unit) i.castSucc).elem?).bind
    (Fin.lastCases (some (Fin.last x.card)) some) = some i
  simp [MarkedPos.elem?]

/-- Both ways back agree after forgetting the promoted point. -/
theorem promotedDrop_forget :
    promotedDrop.{u} ≫ promotedForget = promotedMerge ≫ promotedForget := by
  refine NatTrans.ext (funext fun x => funext fun (i : Fin (x.card + 2)) => ?_)
  change ((MarkedPos.sendLast (n := x.card + 1) .base i).elem?).bind
      (fun k => (MarkedPos.sendLast .base k).elem?) =
    ((Fin.lastCases (some (Fin.last x.card)) some i : Option (Fin (x.card + 1)))).bind
      (fun k => (MarkedPos.sendLast .base k).elem?)
  induction i using Fin.lastCases <;> simp [MarkedPos.sendLast, MarkedPos.elem?]

end MarkedFin

/-- The cube under the retraction. -/
noncomputable def retractionCube :
    ((NMarked.{u} (Fin 2) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ NFin.{u} :=
  splittingCube MarkedFin.promotedForget MarkedFin.promotedIncl MarkedFin.promotedDrop
    MarkedFin.promotedMerge MarkedFin.promotedIncl_drop MarkedFin.promotedIncl_merge
    MarkedFin.promotedDrop_forget

/-- Forgetting the promoted point, as pointed sets. -/
theorem nerveHomotopy_promotedForget :
    nerveHomotopy MarkedFin.forgetPromoted.{u} ≫ NMarked.collapse =
      nerveHomotopy MarkedFin.promotedForget :=
  nerveHomotopy_whiskerRight _ _

/-- The start of the cube is forgetting the promoted point along the minimum. -/
theorem ι₀_retractionCube :
    ι₀ ≫ retractionCube.{u} =
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ minMap) ≫
        nerveHomotopy MarkedFin.promotedForget :=
  (ι₀_splittingCube _ _ _ _ _ _ _).trans (nerveSquare_min _).symm

/-- The end of the second coordinate forgets the promoted point. -/
theorem one_retractionCube :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷ Δ[1] ≫ retractionCube.{u} =
      fst _ _ ≫ nerveHomotopy MarkedFin.promotedForget :=
  one_splittingCube _ _ _ _ _ _ _

/-- The end of the first coordinate forgets the promoted point. -/
theorem fstOne_retractionCube :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷ Δ[1] ▷ Δ[1] ≫ retractionCube.{u} =
      fst _ _ ≫ nerveHomotopy MarkedFin.promotedForget :=
  fstOne_splittingCube _ _ _ _ _ _ _

/-- The start of the first coordinate adds a point and forgets it. -/
theorem fstZero_retractionCube :
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ▷ Δ[1] ≫ retractionCube.{u} =
      nerveMap MarkedFin.promote ▷ Δ[1] ▷ Δ[1] ≫ forgetAddedSquare ≫ NMarked.collapse := by
  refine (fstZero_splittingCube _ _ _ _ _ _ _).trans (Eq.symm ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ NMarked.collapse)
    (nerveMap_whiskerRight_nerveSquare _ _ _ _ _ _))).trans ?_
  refine (nerveSquare_whiskerRight _ _ _ _ _ MarkedFin.collapse).trans ?_
  exact nerveSquare_congr rfl rfl rfl rfl (fun _ => heq_of_eq (MarkedFin.collapse.map_id _))
    (fun _ => HEq.rfl) (fun _ => HEq.rfl) fun _ => heq_of_eq (MarkedFin.collapse.map_id _)

/-- The end of the cube: the promoted point goes back to the first marked one, and the marked
point is forgotten. -/
theorem ι₁_retractionCube :
    ι₁ ≫ retractionCube.{u} =
      (nerveHomotopy MarkedFin.promotedToFirst ≫ NMarked.relabel NMarked.keepFst) ▷ Δ[1] ≫
        nerveHomotopy MarkedFin.forgetMarked := by
  refine (ι₁_splittingCube _ _ _ _ _ _ _).trans (Eq.symm ?_)
  refine (congrArg (fun φ : nerve (MarkedFin.{u} (Fin 2)) ⊗ Δ[1] ⟶ nerve (MarkedFin.{u} Unit) =>
    φ ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetMarked)
    (nerveHomotopy_whiskerRight MarkedFin.promotedToFirst
      (MarkedFin.relabel NMarked.keepFst))).trans ?_
  refine (nerveHomotopy_whiskerRight_nerveHomotopy _ _).trans ?_
  refine nerveSquare_congr ?_ ?_ ?_ ?_ (fun x => ?_) (fun x => ?_) (fun x => ?_) fun x => ?_
  · rw [Functor.assoc, Functor.assoc, ← MarkedFin.promote_collapse]
    rfl
  · rw [Functor.id_comp, ← MarkedFin.promote_collapse]
  · rw [Functor.assoc, Functor.assoc, MarkedFin.relabel_collapse, MarkedFin.relabel_collapse]
  · rw [Functor.id_comp, MarkedFin.relabel_collapse, MarkedFin.relabel_collapse]
  · refine heq_of_eq (funext fun (i : Fin (x.card + 2)) => ?_)
    change MarkedPos.keepMap (fun k => (MarkedPos.lastToFirst x.card k).relabel NMarked.keepFst) i =
      Fin.lastCases (some (Fin.last x.card)) some i
    induction i using Fin.lastCases with
    | last => simp [MarkedPos.keepMap]
    | cast i =>
      induction i using Fin.lastCases <;>
        simp [MarkedPos.keepMap, MarkedPos.lastToFirst, MarkedPos.relabel, MarkedPos.keep,
          NMarked.keepFst]
  · refine heq_of_eq (funext fun (i : Fin (x.card + 1)) => ?_)
    change ((MarkedPos.lastToFirst x.card i).relabel NMarked.keepFst).elem? =
      (MarkedPos.sendLast .base i).elem?
    induction i using Fin.lastCases <;>
      simp [MarkedPos.lastToFirst, MarkedPos.sendLast, MarkedPos.relabel, MarkedPos.elem?,
        NMarked.keepFst]
  · refine heq_of_eq (funext fun (i : Fin (x.card + 2)) => ?_)
    change MarkedPos.forgetKept (x.card + 1) i = (MarkedPos.sendLast .base i).elem?
    induction i using Fin.lastCases <;>
      simp [MarkedPos.forgetKept, MarkedPos.sendLast, MarkedPos.elem?]
  · refine heq_of_eq (funext fun (i : Fin (x.card + 1)) => ?_)
    change MarkedPos.forgetKept x.card i = (MarkedPos.sendLast .base i).elem?
    induction i using Fin.lastCases <;>
      simp [MarkedPos.forgetKept, MarkedPos.sendLast, MarkedPos.elem?]

end InfinityCat
