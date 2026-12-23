/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.CentralTwist
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Actions of the centre and homotopies

On trivial torsors an action `BG × BZ ⟶ BG` of the centre is homotopic over the algebras to
multiplication, and between classifying stacks every map with this property is an action of the
centre.  So a map that is naturally equivalent to an action of the centre is one as well.

## Main results

* `LanglandsStatement.IsCentralAction.exists_homotopy`
* `LanglandsStatement.isCentralAction_of_homotopy`
* `LanglandsStatement.IsCentralAction.of_areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace LanglandsStatement

variable {k H Hz : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing Hz]
  [HopfAlgebra k Hz] {i : H →ₐc[k] Hz} {hi : IsCentreInclusion i} {BG BZ : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {ηZ : classifyingPoints k Hz ⟶ BZ.obj}
  {m m' : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}

/-- The values of an action on trivial torsors lie over their algebras. -/
theorem classifyingPair_action_proj : (classifyingPair η ηZ ≫ m.left) ≫ BG.proj =
    (classifying (groupProd (affineGroupFunctor k H)
      (affineGroupFunctor k Hz))).animatedPoints.hom := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w m)).trans ?_)
  refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w η)).trans (Over.w _))

/-- On trivial torsors an action of the centre is homotopic over the algebras to multiplication. -/
theorem IsCentralAction.exists_homotopy (h : IsCentralAction η ηZ hi m) :
    ∃ F : (classifying (groupProd (affineGroupFunctor k H)
        (affineGroupFunctor k Hz))).animatedPoints.left ⊗ Δ[1] ⟶ BG.points,
      F ≫ BG.proj = fst _ _ ≫ (classifying (groupProd (affineGroupFunctor k H)
        (affineGroupFunctor k Hz))).animatedPoints.hom ∧
      ι₀ ≫ F = classifyingPair η ηZ ≫ m.left ∧
      ι₁ ≫ F = (animatedPointsMap (classifyingMap (centreMultiplication hi))).left ≫ η.left := by
  obtain ⟨F, hF, h₀, h₁⟩ := (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy
    (leftFibrations.isCoCartesianFibration BG.property)).1 h.2.2
  exact ⟨F, hF.comp_eq.trans (congrArg (fst _ _ ≫ ·) classifyingPair_action_proj), h₀, h₁⟩

/-- Between classifying stacks, a map that is homotopic over the algebras to multiplication on
trivial torsors is an action of the centre. -/
theorem isCentralAction_of_homotopy (hη : IsClassifyingStack k H η)
    (hηZ : IsClassifyingStack k Hz ηZ)
    (F : (classifying (groupProd (affineGroupFunctor k H)
      (affineGroupFunctor k Hz))).animatedPoints.left ⊗ Δ[1] ⟶ BG.points)
    (hF : F ≫ BG.proj = fst _ _ ≫ (classifying (groupProd (affineGroupFunctor k H)
      (affineGroupFunctor k Hz))).animatedPoints.hom)
    (h₀ : ι₀ ≫ F = classifyingPair η ηZ ≫ m.left)
    (h₁ : ι₁ ≫ F =
      (animatedPointsMap (classifyingMap (centreMultiplication hi))).left ≫ η.left) :
    IsCentralAction η ηZ hi m := by
  have hBG : leftFibrations BG.proj := BG.property
  refine ⟨hη, hηZ, (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy
    hBG.isCoCartesianFibration).2 ⟨F, ⟨hF.trans ?_, fun _ => hBG.isCoCartesianEdge _⟩, h₀, h₁⟩⟩
  exact (congrArg (fst _ _ ≫ ·) classifyingPair_action_proj).symm

/-- A map that is naturally equivalent over the algebras to an action of the centre is one. -/
theorem IsCentralAction.of_areNaturallyEquivalentOver (h : IsCentralAction η ηZ hi m)
    (e : AreNaturallyEquivalentOver BG.proj m.left m'.left) : IsCentralAction η ηZ hi m' := by
  have hBG := leftFibrations.isCoCartesianFibration BG.property
  exact ⟨h.1, h.2.1, CatTransfer.areNaturallyEquivalentOver_trans hBG
    (CatTransfer.areNaturallyEquivalentOver_comp_left _
      (CatTransfer.areNaturallyEquivalentOver_symm hBG e)) h.2.2⟩

end LanglandsStatement
