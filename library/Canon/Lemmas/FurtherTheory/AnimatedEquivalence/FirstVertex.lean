import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.TangleGeneral.Fibration.Anodyne

/-!
# The first vertex of a simplex

A simplex contracts onto its first vertex, so the first vertex is an anodyne extension and a Kan
fibration lifts simplices from their first vertex.

## Main results

* `FurtherTheory.AnimatedEquivalence.anodyneExtensions_firstVertex`
* `FurtherTheory.AnimatedEquivalence.exists_lift_firstVertex`
-/

universe v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SSet InfinityCat

namespace FurtherTheory.AnimatedEquivalence

/-- The first vertex of a simplex, as a constant map and as a map of simplices. -/
theorem const_eq_map_const (n : ℕ) :
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ (Δ[n] : SSet.{v})) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) := by
  ext d x
  exact SSet.stdSimplex.ext _ _ fun _ => rfl

/-- The first vertex of a simplex is an anodyne extension. -/
theorem anodyneExtensions_firstVertex (n : ℕ) : SSet.anodyneExtensions
    (SSet.stdSimplex.{v}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) := by
  have hm : Mono (SSet.stdSimplex.{v}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) :=
    SSet.stdSimplex.isTerminalObj₀.mono_from _
  refine TangleGeneral.anodyneExtensions_of_isWeakEquivalence
    (HigherCat.isWeakEquivalence_of_homotopyInverse _ (SSet.stdSimplex.isTerminalObj₀.from _)
      (congrArg _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)) ?_)
  rw [← const_eq_map_const, comp_const]
  refine HigherCat.HomotopyClass.mk_eq_of_homotopy (HigherCat.homotopyOfEnds
    (lift (snd _ _) (fst _ _) ≫ pullToZero n) ?_ ?_)
  · refine Eq.trans ?_ (lift_zero_pullToZero n)
    rw [← Category.assoc]
    rfl
  · refine Eq.trans ?_ (lift_one_pullToZero n)
    rw [← Category.assoc]
    rfl

open SSet.modelCategoryQuillen in
/-- A Kan fibration lifts simplices from their first vertex. -/
theorem exists_lift_firstVertex {X Y : SSet.{v}} (p : X ⟶ Y) [HomotopicalAlgebra.Fibration p]
    (m : ℕ) (y : Y _⦋m⦌) (z : X _⦋0⦌)
    (h : p.app _ z = Y.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op y) :
    ∃ x : X _⦋m⦌, p.app _ x = y ∧ X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op x = z := by
  have hl := anodyneExtensions_firstVertex.{v} m p
    ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance)
  have sq : CommSq (SSet.yonedaEquiv.symm z)
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0)) p (SSet.yonedaEquiv.symm y) :=
    ⟨(SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg _ h).trans
      (SSet.yonedaEquiv_symm_naturality_left _ _).symm)⟩
  refine ⟨SSet.yonedaEquiv sq.lift, ?_, ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg _ sq.fac_right).trans
      (SSet.yonedaEquiv.apply_symm_apply y))
  · exact (SSet.yonedaEquiv_naturality _ _).trans ((congrArg _ sq.fac_left).trans
      (SSet.yonedaEquiv.apply_symm_apply z))

end FurtherTheory.AnimatedEquivalence
