import Canon.Lemmas.HeegaardFloer.Proofs.DiagramExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.RankBridge
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.PlusStageSteps

/-!
# The rank of one structure

The plus homology of the generators of one structure does not depend on the diagram of a rational
homology sphere, and the index of `U` on it is the rank of the folded complex of these generators.
So each structure has one rank, seen on every diagram of positive genus at a generic path.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.LargeSurgery.exists_classRank`: the rank of a structure.
-/

open scoped Manifold ContDiff Polynomial

open Set Module HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels

open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.LargeSurgery

open _root_.FloerTheory.LargeSurgery

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- At a generic path the index of `U` on the plus homology of the generators of a structure is
the rank of their folded complex. -/
theorem holdsForGenericPath_variableIndex_eq_folded
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    D.HoldsForGenericPath fun J =>
      VariableHasFiniteIndex (ZMod 2) (D.homology J .plus (D.spinGenerators s)) ∧
      variableIndex (ZMod 2) (D.homology J .plus (D.spinGenerators s)) +
          finrank (ZMod 2) (LinearMap.range (foldedDifferential
            fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
              (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
              (y.1 : D.SymProduct))) =
        finrank (ZMod 2) (LinearMap.ker (foldedDifferential
            fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
              (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
              (y.1 : D.SymProduct))) := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have hd : 0 < D.genus + 1 - 1 := by omega
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨U, hUo, hU, S, hS, hSd, hP⟩ :=
    holdsForGenericPath_infinity_sq hY D hg (D.spinGenerators s)
      (isClassClosed_spinGenerators hd s)
  refine ⟨U, hUo, hU, S, hS, hSd, fun J hJ => ?_⟩
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  have H := isGradedBy_levelCount J.1 (hM (D.spinGenerators s))
    (RationalGrading.gradingIndeterminacy_eq_zero hY D hg (D.spinGenerators s))
  set c := fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
    (range ∘ D.lower) (range ∘ D.upper) D.basepoint J.1 (x.1 : D.SymProduct) (y.1 : D.SymProduct)
  let : Module (ZMod 2) (levelHomology c Flavour.plus.levels) :=
    Module.compHom _ (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
  have : IsScalarTower (ZMod 2) (ZMod 2)[X] (levelHomology c Flavour.plus.levels) :=
    .of_algebraMap_smul fun _ _ => rfl
  exact hasFiniteIndex_and_index_eq_folded H
    (foldedDifferential_sq H (hP J hJ))

/-- **Each structure has one rank** on all diagrams of positive genus. -/
theorem exists_classRank (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ r : ℤ, ∀ D : AnalyticDiagram o, 0 < D.genus → D.HoldsForGenericPath fun J =>
      r + finrank (ZMod 2) (LinearMap.range (foldedDifferential
          fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
            (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
            (y.1 : D.SymProduct))) =
        finrank (ZMod 2) (LinearMap.ker (foldedDifferential
          fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
            (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
            (y.1 : D.SymProduct))) := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  obtain ⟨D₀, hg₀, -⟩ := RationalGrading.exists_diagram o hY
  have hd₀ : 0 < D₀.genus + 1 - 1 := by omega
  have hsq : ∀ (E : AnalyticDiagram o) (hd : 0 < E.genus + 1 - 1),
      HasSquareZeroOn (pointed E hd) (E.spinGenerators s) := fun E hd =>
    hasSquareZeroOn_of_isAdmissible MinusParity.systemInputs rfl
      (_root_.FloerAnalysis.RationalGrading.isAdmissible_pointed hY E hd)
      (isClassClosed_spinGenerators hd s)
  have hplus : (-1 : ℤ) ∉ Flavour.plus.levels := fun h =>
    absurd (show (0 : ℤ) ≤ -1 from h) (by omega)
  -- one value on the fixed diagram
  obtain ⟨P, P', hP, hP', hPP⟩ := (arePlusEquivalentOn_spinGenerators hY D₀ D₀ hd₀ hd₀
    s).exists_homology_equiv (hsq D₀ hd₀) (hsq D₀ hd₀) hplus (data D₀ hd₀) (data D₀ hd₀)
  have hF₀ := holdsForGenericPath_variableIndex_eq_folded hY D₀ hg₀ s
  have hP₁ := AnalyticBridge.holdsForGenericPath_of_data D₀ hd₀ (P := P) hP
  have hP₁' := AnalyticBridge.holdsForGenericPath_of_data D₀ hd₀ (P := P') hP'
  obtain ⟨Ja, ha, haF⟩ := exists_path D₀ (holdsForGenericPath_and D₀ hP₁ hF₀)
  refine ⟨variableIndex (ZMod 2) (D₀.homology Ja .plus (D₀.spinGenerators s)), fun D hg => ?_⟩
  have hd : 0 < D.genus + 1 - 1 := by omega
  obtain ⟨Q, Q', hQ, hQ', hQQ⟩ := (arePlusEquivalentOn_spinGenerators hY D₀ D hd₀ hd
    s).exists_homology_equiv (hsq D₀ hd₀) (hsq D hd) hplus (data D₀ hd₀) (data D hd)
  have hQ₁ := AnalyticBridge.holdsForGenericPath_of_data D₀ hd₀ (P := Q) hQ
  obtain ⟨Jb, hb₁, hb₂, hbF⟩ :=
    exists_path D₀ (holdsForGenericPath_and D₀ hP₁' (holdsForGenericPath_and D₀ hQ₁ hF₀))
  obtain ⟨U, hUo, hU, S, hS, hSd, hgen⟩ := holdsForGenericPath_and D
    (AnalyticBridge.holdsForGenericPath_of_data D hd (P := Q') hQ')
    (holdsForGenericPath_variableIndex_eq_folded hY D hg s)
  refine ⟨U, hUo, hU, S, hS, hSd, fun J hJ => ?_⟩
  obtain ⟨hJ', hfin, hidx⟩ := hgen J hJ
  obtain ⟨e⟩ := hPP Ja Jb ha hb₁ (0 : Fin 1) (0 : Fin 1)
  obtain ⟨e'⟩ := hQQ Jb J.1 hb₂ hJ' (0 : Fin 1) (0 : Fin 1)
  rw [← hidx, show variableIndex (ZMod 2) (D₀.homology Ja .plus (D₀.spinGenerators s)) =
    variableIndex (ZMod 2) (D.homology J.1 .plus (D.spinGenerators s)) from
      variableIndex_congr (e.trans e') haF.1 hfin]

end FurtherProofs.DInvariant.FloerTheory.LargeSurgery

end
