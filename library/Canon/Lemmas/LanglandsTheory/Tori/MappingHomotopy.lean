import Canon.LanglandsStatement.CentralTwist

/-!
# Moves at a point along a homotopy

A family `h` over `J` of moves of the values of maps at the points of their domain acts on pairs
of a simplex of a mapping object and a simplex of `J`: the simplex of `J` is read at the point of
the simplex under a point of the domain.  So homotopic moves give homotopic maps of mapping
objects over the base.

See more: Lurie, *Higher topos theory*, 3.2.2.12.

## Main definitions and results

* `LanglandsTheory.postcompCylinder`: the map.
* `LanglandsTheory.lift_postcompCylinder`: its value at a point of `J`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  InfinityCat

namespace LanglandsTheory

variable {S J : SSet.{u}} {N W W' : Over S} (h : pullback W.hom N.hom ⊗ J ⟶ W'.left)
  (hh : h ≫ W'.hom = fst _ _ ≫ pullback.fst W.hom N.hom ≫ W.hom)

/-- The point of `W ×_S N` under a point of the domain of a simplex, and the value there of a
simplex of `J`. -/
def pointPair {n : SimplexCategoryᵒᵖ} (x : MappingSimplex N W n)
    (r : SSet.stdSimplex.obj n.unop ⟶ J) :
    ((arrowsOut N).obj (Over.mk x.base)).left ⟶ pullback W.hom N.hom ⊗ J :=
  lift (pullback.lift x.map.left (pullback.snd _ _) (Over.w x.map))
    (pullback.fst _ _ ≫ pullback.fst _ _ ≫ r)

/-- A simplex of a mapping object moved along a simplex of `J`. -/
def movedSimplex {n : SimplexCategoryᵒᵖ} (x : MappingSimplex N W n)
    (r : SSet.stdSimplex.obj n.unop ⟶ J) : MappingSimplex N W' n :=
  MappingSimplex.mk x.base (Over.homMk (pointPair x r ≫ h) (by
    refine (Category.assoc _ _ _).trans ((congrArg (pointPair x r ≫ ·) hh).trans ?_)
    refine (lift_fst_assoc _ _ _).trans ?_
    exact (pullback.lift_fst_assoc _ _ _ _).trans (Over.w x.map)))

/-- **The cylinder of moves along a homotopy.** -/
def postcompCylinder : (mappingFibration N W).left ⊗ J ⟶ (mappingFibration N W').left where
  app _ := ↾fun x => movedSimplex h hh x.1 (SSet.yonedaEquiv.symm x.2)
  naturality {n m} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ h) ?_
    have e : SSet.yonedaEquiv.symm (J.map θ x.2) =
        SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm x.2 :=
      SSet.yonedaEquiv.injective (by
        rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
        rfl)
    refine Eq.trans ?_ (comp_lift _ _ _).symm
    refine congrArg₂ lift (pullback.hom_ext ?_ ?_) ?_
    · refine (pullback.lift_fst _ _ _).trans ?_
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
    · refine (pullback.lift_snd _ _ _).trans ?_
      refine ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)).symm
      exact pullback.lift_snd _ _ _
    · refine (congrArg (_ ≫ _ ≫ ·) e).trans ?_
      refine Eq.trans ?_ ((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)).symm
      refine congrArg (_ ≫ ·) ?_
      exact ((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)).symm

/-- The cylinder lies over the base. -/
theorem postcompCylinder_hom :
    postcompCylinder h hh ≫ (mappingFibration N W').hom = fst _ _ ≫ (mappingFibration N W).hom :=
  rfl

/-- At a point of `J` the cylinder is the move at that point. -/
theorem lift_postcompCylinder (j : J _⦋0⦌)
    (g : Over.mk (pullback.fst W.hom N.hom ≫ W.hom) ⟶ W')
    (hg : lift (𝟙 _) (SSet.const j) ≫ h = g.left) :
    lift (𝟙 _) (SSet.const j) ≫ postcompCylinder h hh = (mappingFibration.postcompAt g).left := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext ?_)
  refine Eq.trans ?_ (congrArg (pullback.lift x.map.left (pullback.snd _ _) (Over.w x.map) ≫ ·) hg)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ h) ?_
  have : SSet.yonedaEquiv.symm ((SSet.const j : _ ⟶ J).app n x) = SSet.const j :=
    SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)
  refine Eq.trans ?_ (comp_lift _ _ _).symm
  refine congrArg₂ lift (Category.comp_id _).symm ?_
  refine Eq.trans ?_ (SSet.comp_const _ _).symm
  exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) this).trans (SSet.comp_const _ _))).trans
    (SSet.comp_const _ _)

end LanglandsTheory

end
