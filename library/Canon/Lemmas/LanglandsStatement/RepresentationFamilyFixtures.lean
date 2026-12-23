import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject
import Canon.Lemmas.LanglandsStatement.TwoPointMaps

/-!
# Sheaves for tests of the families of representations

On the spaces over the one-label colour, for the prestack with two points, the degree of a free
module can be read off from the point at the marked point, so the sheaf tells the two constant maps
apart.
-/

namespace LanglandsStatement.RepresentationFamilyFixtures

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat
open CentralTwistFixtures
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

variable (k : Type u) [Field k] [CharZero k]

/-- The constant map with one of the two values, as a point over the part of the colour. -/
def partVertex (b : Bool) :
    SSet.stdSimplex.obj ⦋0⦌ ⟶ wholePartPoints (spectrum k) (twoPoints k) 0 :=
  pullback.lift (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ wholePart))
    (pullback.lift (representationVertex k b) (SSet.yonedaEquiv.symm (groundPoint k))
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ operationTuples.toAlgebras (spectrum k))
        (representationVertex_hom k b))).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ snd _ _) (pullback.lift_fst _ _ _)).trans
            ((SSet.yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv_symm_comp _ _).symm)))))
    (by
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ representationPoints.toOperation (spectrum k) (twoPoints k))
          (pullback.lift_fst _ _ _)).trans ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (operationTuples (spectrum k)).hom ≫ fst _ _)
              (representationVertex_hom k b)).trans (Category.assoc _ _ _).symm)))).symm
      rw [tupleVertex]
      erw [pullback.lift_fst]
      refine (SSet.yonedaEquiv_symm_comp _ _).trans
        (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
      exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))

/-- At the marked point a constant map has its constant as value. -/
theorem whichPoint_markedValue (b : Bool) :
    whichPoint.app _ ((markedValue (spectrum k) (twoPoints k) 0 0).app _
      (SSet.yonedaEquiv (partVertex k b))) = ⟨b⟩ := by
  let p := SSet.yonedaEquiv (partVertex k b ≫
    pullback.lift (wholePartPoints.point (spectrum k) (twoPoints k) 0)
      (pointMark (spectrum k) (twoPoints k) 0 0)
      (pointMark_hom (spectrum k) (twoPoints k) 0 0).symm)
  have hl : mappingFibration.pairLeft p = constantPoint (operationIncidence (spectrum k))
      (operationTuples.toAlgebras (spectrum k)) (tupleVertex k) b := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    exact (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      ((congrArg (partVertex k b ≫ ·) (pullback.lift_fst _ _ _)).trans (by
        unfold partVertex
        erw [pullback.lift_snd_assoc, pullback.lift_fst]
        rfl)))).trans
            (Equiv.apply_symm_apply _ _)
  have hz := (mappingFibration.pairRight_hom p).trans
    (congrArg MappingSimplex.base hl)
  have hp := (mappingFibration.evalSimplex_congr (h := mappingFibration.pairRight_hom p) (h' := hz)
    hl rfl)
  have hv : (markedValue (spectrum k) (twoPoints k) 0 0).app _
      (SSet.yonedaEquiv (partVertex k b)) = (pullback.fst (twoPoints k).proj
        (operationTuples.toAlgebras (spectrum k))).app _ (mappingFibration.evalSimplex
          (mappingFibration.pairLeft p) (mappingFibration.pairRight p)
          (mappingFibration.pairRight_hom p)) := by
    refine Eq.trans ?_ (congrArg (fun q => (pullback.fst (twoPoints k).proj
      (operationTuples.toAlgebras (spectrum k))).app (op ⦋0⦌)
        ((mappingFibration.evalMap (operationIncidence (spectrum k))
          ((Over.pullback (operationTuples.toAlgebras (spectrum k))).obj (twoPoints k).obj)).app
            (op ⦋0⦌) q)) (SSet.yonedaEquiv_comp (partVertex k b) _).symm)
    rfl
  refine (congrArg (fun y => whichPoint.app (op ⦋0⦌) y) ((hv.trans (congrArg _ hp)).trans
    (evalSimplex_constantPoint (operationIncidence (spectrum k))
      (operationTuples.toAlgebras (spectrum k)) (tupleVertex k)
      (mappingFibration.pairRight p) hz b))).trans ?_
  exact whichPoint_pointSection b _

/-- On the points over the part the twist exchanges the constant maps. -/
theorem partVertex_twist (b : Bool) (ha) (hω) :
    partVertex k b ≫ partPoints.map
        (dgPointsOverMap (a := representationPoints.toAlgebras (spectrum k) (twoPoints k))
          (a' := representationPoints.toAlgebras (spectrum k) (twoPoints k))
          (representationTwist (spectrum k) (W := twoPoints k) (V := twoPoints k) (swapAction k)
            (constantSystem k true)).left ha) hω (wholeVertex.{u} 0) =
      partVertex k (Bool.xor b true) := by
  refine pullback.hom_ext ?_ (pullback.hom_ext ?_ ?_)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm))
  · unfold partVertex partPoints.map dgPointsOverMap
    repeat' first
      | erw [pullback.lift_fst]
      | erw [pullback.lift_snd]
      | erw [pullback.lift_fst_assoc]
      | erw [pullback.lift_snd_assoc]
      | simp only [Category.assoc]
    exact representationTwist_representationVertex k b
  · unfold partVertex partPoints.map dgPointsOverMap
    repeat' first
      | erw [pullback.lift_fst]
      | erw [pullback.lift_snd]
      | erw [pullback.lift_fst_assoc]
      | erw [pullback.lift_snd_assoc]
      | simp only [Category.assoc]

/-- The value at the marked point, read as one of the two points. -/
def markedBool : wholePartPoints (spectrum k) (twoPoints k) 0 ⟶ boolSet.{u} :=
  markedValue (spectrum k) (twoPoints k) 0 0 ≫ whichPoint

/-- The sheaf whose degree is read off at the marked point. -/
def separatingSheaf :
    (sheafFamily (representationPoints.toOperation (spectrum k) (twoPoints k))
      (representationPoints.toAlgebras (spectrum k) (twoPoints k))) _⦋0⦌ :=
  casesObject _ _ (wholeVertex.{u} 0) (markedBool k)

/-- Its modules at the two constant maps differ. -/
theorem separatingSheaf_separates :
    (separatingSheaf k).2.1.app _ (SSet.yonedaEquiv (partVertex k false)) ≠
      (separatingSheaf k).2.1.app _ (SSet.yonedaEquiv (partVertex k true)) := by
  intro h
  have hb := casesSection_separates (k := k) h
  exact Bool.false_ne_true (congrArg ULift.down ((whichPoint_markedValue k false).symm.trans
    (hb.trans (whichPoint_markedValue k true))))

end

end LanglandsStatement.RepresentationFamilyFixtures
