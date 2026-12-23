import Canon.LanglandsStatement.CentralTwist

/-!
# Composites of post-compositions at a point

Post-composition with a map out of `W ×_S N` moves the value of a map at a point of `N` using that
point.  Moving by the projection does nothing, and two moves in a row are the move by the first
followed by the second at the same point.  So a twist that has an inverse at every point has an
inverse on mapping objects.

## Main results

* `LanglandsTheory.postcompAt_fst`
* `LanglandsTheory.postcompAt_comp`
* `LanglandsTheory.postcompAt_comp_of_inverse`
-/

noncomputable section

universe u

open CategoryTheory Limits InfinityCat

namespace LanglandsTheory

variable {S : SSet.{u}} {N W W' W'' : Over S}

/-- The pair of a moved value and the point at which it was moved. -/
def moveWithPoint (g : Over.mk (pullback.fst W.hom N.hom ≫ W.hom) ⟶ W') :
    Over.mk (pullback.fst W.hom N.hom ≫ W.hom) ⟶ Over.mk (pullback.fst W'.hom N.hom ≫ W'.hom) :=
  Over.homMk (U := Over.mk (pullback.fst W.hom N.hom ≫ W.hom))
    (pullback.lift g.left (pullback.snd _ _) ((Over.w g).trans pullback.condition))
    ((pullback.lift_fst_assoc _ _ _ _).trans (Over.w g))

/-- Moving by the projection does nothing. -/
theorem postcompAt_fst :
    mappingFibration.postcompAt (N := N)
      (Over.homMk (U := Over.mk (pullback.fst W.hom N.hom ≫ W.hom)) (V := W)
        (pullback.fst W.hom N.hom) rfl) = 𝟙 (mappingFibration N W) := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
    fun x ↦ ?_))
  exact congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

/-- Two moves in a row are the move by the first followed by the second at the same point. -/
theorem postcompAt_comp (g : Over.mk (pullback.fst W.hom N.hom ≫ W.hom) ⟶ W')
    (g' : Over.mk (pullback.fst W'.hom N.hom ≫ W'.hom) ⟶ W'') :
    mappingFibration.postcompAt g ≫ mappingFibration.postcompAt g' =
      mappingFibration.postcompAt (moveWithPoint g ≫ g') := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
    fun x ↦ ?_))
  refine congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ g'.left) (pullback.hom_ext ?_ ?_)
  · refine (pullback.lift_fst _ _ _).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
  · refine (pullback.lift_snd _ _ _).trans ?_
    exact ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).symm

/-- A move with an inverse at every point is inverted by it on mapping objects. -/
theorem postcompAt_comp_of_inverse (g : Over.mk (pullback.fst W.hom N.hom ≫ W.hom) ⟶ W')
    (g' : Over.mk (pullback.fst W'.hom N.hom ≫ W'.hom) ⟶ W)
    (h : (moveWithPoint g ≫ g').left = pullback.fst W.hom N.hom) :
    mappingFibration.postcompAt g ≫ mappingFibration.postcompAt g' =
      𝟙 (mappingFibration N W) := by
  rw [postcompAt_comp, ← postcompAt_fst (N := N) (W := W)]
  exact congrArg mappingFibration.postcompAt (Over.OverMorphism.ext h)

end LanglandsTheory

end
