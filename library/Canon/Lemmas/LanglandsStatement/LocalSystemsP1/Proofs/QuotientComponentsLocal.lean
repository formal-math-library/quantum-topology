import Canon.Lemmas.DerivedGeometry.AffineStack.Products
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.SpecPostnikovLocal
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitTrivialPoints
import Canon.Lemmas.DerivedGeometry.Sieves.RelativeStacks
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LoopsAdjointQuotient
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.ClassifyingPostnikovLocal

/-!
# The adjoint quotient at the trivial points of the square of `T ⊕ N`

Up to an equivalence the adjoint quotient is a left fibration over the classifying stack whose
base change to the trivial torsor is `Spec` of the Lie algebra.  So it is local along the square of
a split extension at the points over trivial torsors, hence at the components of the origin.

## Main results

* `LanglandsStatement.ProjectiveLine.restricts_quotientComponents`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.CatTransfer InfinityCat.LeftLocalization DerivedGeometry

noncomputable section

namespace LanglandsStatement.ProjectiveLine

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H]

/-- **The adjoint quotient is local along a split square at the components of the origin.** -/
theorem restricts_quotientComponents (hT : InfinityCat.IsEquivalence (toAnimated k))
    {BG : Prestack k} {Q : Over (animatedAlgebras k : SSet.{u + 1})}
    {η : classifyingPoints k H ⟶ BG.obj} {η' : (adjointQuotient k H).animatedPoints ⟶ Q}
    {z : BG.obj ⟶ Q}
    (hη : SSet.IsUniversalMapTo IsDerivedStack η) (hη' : SSet.IsUniversalMapTo IsDerivedStack η')
    (hz : AreNaturallyEquivalentOver Q.hom (η ≫ z).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η').left)
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.obj.left) ≫
        arrowSource BG.obj.left)
      ((torsorArrows η).app _ (universalPair R)))
    (hlZ : IsPostnikovLocal BG.obj)
    (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
    [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N]
    (σ : Over.mk (resolvedDiagram (coneFunctor
        (splitSquareZero k T N ((0 : ℕ) : ℤ)).squareCone)) ⟶
      Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom)) :
    Restricts (SSet.cospanToIndex (C := squareShape.{u}) (nerveMap (shapeIncl.{u} WalkingCospan)))
      (SSet.componentFibration (nerveMap (shapeIncl.{u} WalkingCospan))
        (SSet.alongDiagramSection (resolvedDiagram (coneFunctor
          (splitSquareZero k T N ((0 : ℕ) : ℤ)).squareCone))
          (σ ≫ (Over.homMk (sliceEnd (torsorVertex H η)) rfl :
            Over.mk (sliceEnd (torsorVertex H η) ≫ BG.obj.hom) ⟶ BG.obj) ≫ z))) := by
  have hk := isStronglyInitial_ofAlgebraFunctor_ground k
  have hBG : leftFibrations BG.obj.hom := BG.property
  have hQ : leftFibrations Q.hom := hη'.1
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory BG.obj.left := by
    have := hBG.innerFibration
    exact SSet.quasicategory_of_innerFibration BG.obj.hom
  obtain ⟨W, φ, e, η'', -, z₁, hz₁, ηc, u, hφ, he, hη'', hze, -, -, hu, -, -⟩ :=
    exists_adjointQuotient_originFibre η η' z hη hη' hz hk
      (fun V hV => isDerivedStack_relativeMaps_of_isEquivalence hT hη.2.1 hV
        (leftFibrations_sliceEnd _)) hloop (Prestack.isDerivedStack_spec hT _)
  have hW : leftFibrations W.hom := hη''.1
  have hp : leftFibrations (torsorAtlas η).left := leftFibrations_sliceEnd _
  have hP : leftFibrations (pullback.snd φ.left (torsorAtlas η).left ≫
      sliceEnd (torsorVertex H η) ≫ BG.obj.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hφ)
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hp hBG)
  let g := coneInclusion (splitSquareZero k T N ((0 : ℕ) : ℤ)).squareCone
  have : Mono g.left := mono_coneInclusion _
  have hgP : Restricts g (Over.mk (pullback.snd φ.left (torsorAtlas η).left ≫
      sliceEnd (torsorVertex H η) ≫ BG.obj.hom)) := by
    obtain ⟨hu', r, hr, -, h₂⟩ := hu
    obtain ⟨K, K₀, K₁, hK, -⟩ :=
      (areNaturallyEquivalentOver_symm hP.isCoCartesianFibration h₂).exists_invertibleTransformation
    exact Restricts.of_homotopyRetract hP (Over.homMk r hr) (Over.homMk u.left hu') K hK K₀ K₁
      ((restricts_iff_isLocalAlong (Prestack.Spec _).property g).2
        ((isPostnikovLocal_spec hT _).split T N 0))
  obtain ⟨-, r, hr, h₁, h₂⟩ := he
  obtain ⟨K, K₀, K₁, hK, -⟩ := h₁.exists_invertibleTransformation
  obtain ⟨L, L₀, L₁, -, -⟩ :=
    (areNaturallyEquivalentOver_symm hW.isCoCartesianFibration h₂).exists_invertibleTransformation
  obtain ⟨M, M₀, M₁, -, -⟩ :=
    (areNaturallyEquivalentOver_symm hW.isCoCartesianFibration hze).exists_invertibleTransformation
  refine restricts_splitComponents_of_atlas T N
    (hasBackLifts_torsorAtlas η hT hBG (hloop (Translation.torsor (CommAlgCat.of k k)))) hBG hp
    (rlp_slice_torsorVertex H η hBG hk) 0 (hlZ.split T N 0) φ hφ hQ hgP e (Over.homMk r hr) K hK
    K₀ K₁ (fun v => ⟨MapEdge.component L L₀ L₁ v⟩) _ (fun x => ?_) σ
  let v := (torsorAtlas η).left.app (op ⦋0⦌) x
  have hz' : φ.left.app _ (z₁.left.app _ v) = v :=
    congrArg (fun f => f.left.app (op ⦋0⦌) v) hz₁
  exact hp.range_edge ((MapEdge.component M M₀ M₁ v).map φ.left) (hz'.symm ▸ ⟨x, rfl⟩)

end LanglandsStatement.ProjectiveLine

end
