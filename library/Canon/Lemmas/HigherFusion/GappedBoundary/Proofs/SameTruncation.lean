import Canon.CobordismSingularities.Proofs.Looping.LoopedFunctors
import Canon.Lemmas.HigherFusion.GappedBoundary.CommonTruncation
import Canon.Lemmas.HigherFusion.GappedBoundary.PositiveContraction
import Canon.Lemmas.HigherFusion.GappedBoundary.Proofs.PositiveBordModel

/-!
# Theories have the same truncation when their truncations are equivalent

The framed bordisms of positive dimension have one object up to isomorphism, so a symmetric monoidal
functor out of them is determined by its loops. Its loops are the truncation. So two framed theories
agree on the bordisms of positive dimension exactly when their truncations are equivalent.

* `HigherFusion.haveSameTruncation_iff`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord
open CobordismSingularities.Looping

noncomputable section

namespace HigherFusion

/-- The loops of a map out of the bordisms of positive dimension determine it. -/
theorem ho_map_positiveBord_eq_iff {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidal C) {u v : positiveBord ⟶ C} :
    (ho 3).map u = (ho 3).map v ↔
      (ho 2).map (loopGammaToLoopCells positiveBord positiveBase ≫ loopCellsMap u) =
      (ho 2).map (loopGammaToLoopCells positiveBord positiveBase ≫ loopCellsMap v) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Functor.map_comp, Functor.map_comp, ho_map_loopCellsMap_eq
      (fun m K ↦ (isTarget_of_isSymmetricMonoidal hC).kan (m, K)) h]
  have hB := isSymmetricMonoidal_kanReplacement_positiveBord
  have hw := isWeakEquivalence_positiveBordUnit_app
  have h₀ (m : SegalGamma) (L : Fin 3 → SimplexCategory) (hL : L 0 = ⦋0⦌) :
      HigherCat.IsWeakEquivalence (toUnit (((positiveBord ⋙
        (Functor.whiskeringRight _ _ _).obj kanReplacement).obj m).obj (op L))) := by
    rw [show L = (consFunctor 2).obj (⦋0⦌, fun j ↦ L j.succ) from
      funext (Fin.cases hL fun _ ↦ rfl)]
    exact isWeakEquivalence_toUnit_kanReplacement_positiveBord m (op fun j ↦ L j.succ)
  exact ho_map_eq_of_loops positiveBordUnit mono_positiveBordUnit_app hw hB h₀ hC rfl
    (isWeakEquivalence_loopGammaMap_app positiveBordUnit hw
      (fun m K ↦ (isTarget_of_isSymmetricMonoidal hB).kan (m, K)) h₀ rfl
        isWeakEquivalence_toCell_positiveBord) h

/-- **Two theories have the same truncation exactly when their truncations are equivalent**, as
functors from the bordisms of dimensions one to three to the endomorphisms of the unit. -/
theorem haveSameTruncation_iff {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hA : IsSymmetricMonoidal A) {T T' : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj} :
    HaveSameTruncation T T' ↔
      @SSet.π₀.mk (symmMonoidalFun _ _).core (symmMonoidalFun.postcompObj
        (loopGammaToLoopCells (symmMonoidalFun.resolution A) _)
          (truncation emptyBordBase.{0}.down T)) =
      SSet.π₀.mk (symmMonoidalFun.postcompObj
        (loopGammaToLoopCells (symmMonoidalFun.resolution A) _)
          (truncation emptyBordBase.{0}.down T')) := by
  have kA := fun m K ↦ (isTarget_of_isSymmetricMonoidal hA).kan (m, K)
  have hR : IsSymmetricMonoidal (symmMonoidalFun.resolution A) :=
    (isSymmetricMonoidal_iff_of_levelwise (symmMonoidalFun.resolutionUnit A) kA
      (symmMonoidalFun.kanComplex_resolution_obj_obj A)
      (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A)).1 hA
  let j := subGamma.ι (PBordFrGamma 3 3) {x | x.1.2 = fun _ => ∅} Set.univ
  have he : objMap (j.app (0 : ℕ)) positiveBase = emptyBordBase.{0}.down := rfl
  have := isIso_loopGammaMap_ι mem_emptyObjects_of_π₀_mk_eq he
  have h₁ (Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj) :
      symmMonoidalFun.postcompObj (loopGammaToLoopCells (symmMonoidalFun.resolution A) _)
          (truncation emptyBordBase.{0}.down Z) =
        symmMonoidalFun.ofNatTrans (loopGammaToLoopCells _ emptyBordBase.{0}.down ≫
          loopCellsMap (symmMonoidalFun.strictify Z)) :=
    (FurtherTheory.postcompObj_ofNatTrans _ _).trans (congrArg symmMonoidalFun.ofNatTrans
      (loopGammaMap_comp_loopGammaToLoopCells _ rfl))
  have h₂ (Z : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj) :
      (ho 2).map (loopGammaToLoopCells positiveBord positiveBase ≫
        loopCellsMap (j ≫ symmMonoidalFun.strictify Z)) =
      (ho 2).map (loopGammaMap 1 j he) ≫ (ho 2).map (loopGammaToLoopCells _ emptyBordBase.{0}.down ≫
        loopCellsMap (symmMonoidalFun.strictify Z)) := by
    rw [← Functor.map_comp, ← Category.assoc, loopGammaMap_comp_loopGammaToLoopCells,
      Category.assoc, ← loopCellsMap_comp]
  rw [h₁, h₁]
  refine (π₀_mk_eq_iff_ho_map_strictify kA).trans ?_
  refine Iff.trans ?_ (ho_map_eq_iff (kanComplex_loopCells_obj_obj hR))
  refine Iff.trans (iff_of_eq (congrArg₂ (fun a b ↦ (ho 3).map a = (ho 3).map b)
    (symmMonoidalFun.strictify_precomp j T) (symmMonoidalFun.strictify_precomp j T'))) ?_
  rw [ho_map_positiveBord_eq_iff hR, h₂, h₂, cancel_epi]

end HigherFusion
