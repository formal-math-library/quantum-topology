/-
The anomalous theory of a boundary condition as a symmetric monoidal functor.
-/
import Canon.Lemmas.FurtherNotions.AnomalousTheory.ClosedManifolds
import Canon.Lemmas.FurtherNotions.HoTensorStructure.UnitLoops

/-!
# Anomalous theories are symmetric monoidal

The vector spaces and linear maps of the anomalous theory of a boundary condition form a symmetric
monoidal functor on filled surfaces, and on closed 3-manifolds this functor is the field theory.

* `FurtherNotions.exists_tensorFunctor_of_isDBrane`: this statement.
-/

open Bundle CategoryTheory Checks.StateSpaceProduct HigherBord HigherCat
open HigherCat.NUpleSimplicialSpace PrTensor

namespace FurtherNotions

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)

/-- A functor on closed 3-morphisms that turns disjoint unions into tensor products is a symmetric
monoidal functor on filled surfaces. -/
theorem exists_tensorFunctor_extension_eq {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C]
    {V : hoCat (closedCells 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)) ⥤ C}
    (T : HoTensorStructure (filledBord E) (onClosedCells V)) :
    ∃ M : FilledSurface.TensorFunctor hφ C,
      M.functor = FilledSurface.toFilledBord hφ ⋙ V ∧ M.extension = onClosedCells V :=
  ⟨⟨_, _, T, rfl⟩, rfl, rfl⟩

variable {k : Type} [Field k] {B : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 4}
  {Q : BrTensPresentation B A} (hQ : Q.IsStrictAtUnit)

/-- The anomalous theory of a boundary condition `R` for a field theory `S` is a symmetric monoidal
functor on filled surfaces.  The surface without points is filled by the closed 3-manifolds, and
there the functor is `S`. -/
theorem exists_tensorFunctor_of_isDBrane
    {R : (symmMonoidalFun (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) A).Obj}
    {S : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) A).Obj}
    (h : IsDBrane R S) :
    ∃ M : FilledSurface.TensorFunctor hφ (ModuleCat k), M.functor = (anomalousTheory hφ hQ R).1 ∧
      Nonempty (hoCat.map (@closedCellsMap 1 3 _ _
          (PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin 4)) E 4 4)) ⋙ M.extension ≅
        BrTensPresentation.valueEndofunctor (isStrictAtUnitTwo_zeroHom hQ) S ⋙
          BrTensPresentation.evalAtField) := by
  obtain ⟨T⟩ := nonempty_hoTensorStructure_unitLoops (isStrictAtUnitTwo_zeroHom hQ)
  have T' : HoTensorStructure (closedCellsGamma 3 (n := 1)
      (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)) (onClosedCells
        (BrTensPresentation.valueEndofunctor (isStrictAtUnitTwo_zeroHom hQ) R ⋙
          BrTensPresentation.evalAtField)) := T.closedCellsValue R
  obtain ⟨M, hM, hV⟩ := exists_tensorFunctor_extension_eq hφ T'
  refine ⟨M, hM.trans ?_, ?_⟩
  · dsimp only [anomalousTheory, anomalousTheory.read]
    refine congrArg _ ?_
    exact CategoryTheory.Functor.assoc _ _ _
  rw [hV]
  exact Supplements.nonempty_inclusion_comp_linearTheory_iso hQ ⟨R, h⟩

end FurtherNotions
