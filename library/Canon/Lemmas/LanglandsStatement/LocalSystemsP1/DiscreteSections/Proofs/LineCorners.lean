import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.TorsorFibres
import Canon.Lemmas.DerivedGeometry.Postnikov.LocalPathFibreProduct
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitCorners
import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.InfinityCat.FibreTransportsRetraction
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.Proofs.LineApex
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.ChartPostnikovLocal
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Rigidification

/-!
# The square of a split extension at the trivial family on a line

The restriction of a trivial local system on the projective line to a chart is, at ordinary
algebras, a weak equivalence from the component of the trivial torsor to that of its image. As
the families over `T ⊕ N` that are transported to the constant one over `T` are constant, it
satisfies the conditions over the corners of the square of `T ⊕ N`.

## Main results

* `LanglandsStatement.ProjectiveLine.squareCorners_line`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.LeftLocalization
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint DerivedGeometry.TorsorValues
open HigherCat (reached)
open SSet (leftFibrations overFibreMap)

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]

attribute [local instance] algebraRatOf

omit [CharZero k] in
/-- The points over an algebra of the classifying prestack have one vertex. -/
theorem subsingleton_nerve_pointsOver_point (A : CommAlgCat.{u} k) :
    Subsingleton ((nerve (ActedFunctor.PointsOver
      (ActedFunctor.point (affineGroupFunctor k H)) A)) _⦋0⦌) :=
  have : Subsingleton (ActedFunctor.PointsOver
      (ActedFunctor.point (affineGroupFunctor k H)) A) :=
    ⟨fun ⟨_⟩ ⟨_⟩ => congrArg _ (Subsingleton.elim (α := PUnit) _ _)⟩
  (nerveEquiv (C := ActedFunctor.PointsOver
    (ActedFunctor.point (affineGroupFunctor k H)) A)).subsingleton

/-- **The corners of the square of `T ⊕ N` at the trivial family on a line.** -/
theorem squareCorners_line [Algebra.Smooth k H] (hT : InfinityCat.IsEquivalence (toAnimated k))
    {BG : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : SSet.IsUniversalMapTo IsDerivedStack η)
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.obj.left) ≫
        arrowSource BG.obj.left)
      ((torsorArrows η).app _ (universalPair R)))
    (hlZ : IsPostnikovLocal BG.obj)
    {τ : BG.obj ⟶ (localSystems (projectiveLine k) BG).obj}
    (hτ : (mappingFibration.uncurry τ).left =
      pullback.fst BG.obj.hom (schemeDeRham (projectiveLine k)).obj.hom) (i : Fin 2)
    (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] :
    SquareCorners (splitSquareZero k T N ((0 : ℕ) : ℤ))
      (τ ≫ mappingFibration.precomp (chartDeRhamMap (chartIncl k i)) BG.obj)
      (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
        Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) ⟶ BG.obj) := by
  have := animatedAlgebras.quasicategory k
  have hBG : leftFibrations BG.obj.hom := BG.property
  have hk := isStronglyInitial_ofAlgebraFunctor_ground k
  have hP : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom)).hom :=
    rlp_slice_torsorVertex H η hBG hk
  obtain ⟨ψ, hψη, hψ⟩ := exists_torsorsMap_fibrewise hT hη hloop
  let f := τ ≫ mappingFibration.precomp (chartDeRhamMap (chartIncl k i)) BG.obj
  let π : Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) ⟶ BG.obj :=
    Over.homMk (sliceEnd (torsorVertex H η)) rfl
  have hf : (mappingFibration.uncurry f).left = pullback.fst _ _ := by
    refine (mappingFibration.uncurry_precomp_left _ τ).trans ?_
    refine (congrArg (_ ≫ ·) hτ).trans ?_
    exact pullback.lift_fst _ _ _
  have hfr : f ≫ mappingFibration.evalSection (pointSection (chartLineOne k)) BG.obj = 𝟙 _ :=
    (Over.OverMorphism.ext (mappingFibration.comp_evalSection_precomp _ _ τ).symm).trans
      (comp_evalSection_of_trivial BG
        (pointSection (chartLineOne k) ≫ chartDeRhamMap (chartIncl k i)) hτ)
  refine squareCorners_splitSquareZero T N hBG (mappingFibration.leftFibrations_hom hBG) hP
    (fun _ => restricts_squareComponents _ hBG (hlZ.split T N 0) _)
    ((isPostnikovLocal_chartSystems hT hBG hlZ).1.split T N 0)
    (fun R t => ?_) fun t => ?_
  · have h := isWeakEquivalence_pathsMap_line hT η hψ hψη f hf R
      (app_mem_reached_slice_torsorVertex η hBG hk R (SSet.yonedaEquiv t))
    rwa [← SSet.yonedaEquiv_comp, HigherCat.const_yonedaEquiv] at h
  · let A := CommAlgCat.of k (TrivSqZeroExt T N)
    have := subsingleton_nerve_pointsOver_point (H := H) A
    obtain ⟨t'⟩ := SSet.nonempty_fibre_of_rlp hP (discretePoint A)
    exact isWeakEquivalence_restrictFull_transports hBG (mappingFibration.leftFibrations_hom hBG)
      hfr _ ⟨_, app_mem_reached_slice_torsorVertex η hBG hk A t',
        (SSet.transports_of_rlp hP (discreteClass (splitProjection T N)) t' t).map π⟩
      (fun y hy => mem_reached_line_of_transports hT η hψ hψη f hf (splitProjection T N)
        (fun x => ⟨TrivSqZeroExt.inl x, rfl⟩) (fun x y hx hy => TrivSqZeroExt.ext
          ((congrArg (· * y.fst) hx).trans (zero_mul _))
          (by simp [TrivSqZeroExt.snd_mul, show x.fst = 0 from hx, show y.fst = 0 from hy]))
        (app_mem_reached_slice_torsorVertex η hBG hk _ t) hy)
      (isWeakEquivalence_restrictFull_line hT η hψ hψη f hf A)

end LanglandsStatement.ProjectiveLine

end
