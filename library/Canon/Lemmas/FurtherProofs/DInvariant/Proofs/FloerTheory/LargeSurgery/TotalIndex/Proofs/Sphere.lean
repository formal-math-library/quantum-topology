import Canon.Lemmas.FloerTheory.LargeSurgery.FoldedRank
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.EulerStructure.SphereField
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.TotalIndex.Proofs.Count
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Proofs.SphereValue

/-!
# The count of the three-sphere

The diagram of genus one with one generator counts nothing, so the folded complex is a line with
zero differential and the variable of the total plus group has index one.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.LargeSurgery.towerCount_sphere`
-/

open scoped Manifold ContDiff Polynomial

open Set Metric Module HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower FloerAnalysis.IndexAdditivity

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.LargeSurgery

open _root_.FloerTheory.LargeSurgery

/-- **One tower on the three-sphere.** -/
theorem towerCount_sphere :
    towerCount { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
                 orientation := Manifold.sphereOrientation 3 } = 1 := by
  classical
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨D, hD1, hD⟩ := exists_diagram_threeSphere
  have hg : 0 < D.genus := by omega
  have hadm : D.IsAdmissible := fun φ hφ _ y hy =>
    Diag.eq_zero_of_forall_isNull (Diag.isNull_of_isRationalHomologySphere hS)
      D.isDiagram.isPointed (Set.mem_singleton _) hφ y hy
  obtain ⟨V, hV⟩ := exists_totalPlus (Manifold.sphereOrientation 3)
  obtain ⟨J, ⟨e⟩⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (holdsForGenericPath_totalPlus plusMoveInputs (hasPlusSquareZero MinusParity.systemInputs)
      (moves_connect_pointed_diagrams_proved _).2.2 hV D hadm)
  obtain ⟨x₀, -⟩ := SpinClass.spinGenerators_nonempty D hS hg
    (Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single)
  let c := fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
    (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hS D hg
  have H := GradedTower.isGradedBy_levelCount J (hM univ)
    (RationalGrading.gradingIndeterminacy_eq_zero hS D hg univ)
  have hc : ∀ x y n, c x y n = 0 := fun x y n => by
    by_contra hne
    have h := H.degree_eq x y n hne
    rw [Subsingleton.elim x y] at h
    omega
  have hδ : foldedDifferential c = 0 := Finsupp.lhom_ext fun x r => Finsupp.ext fun y => by
    rw [foldedDifferential_single_apply, LinearMap.zero_apply, Finsupp.zero_apply]
    simp [hc]
  have : Finite (univ : Set D.Generator) := Finite.of_subsingleton
  let : Module (ZMod 2) (levelHomology c Flavour.plus.levels) :=
    Module.compHom _ (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
  have : IsScalarTower (ZMod 2) (ZMod 2)[X] (levelHomology c Flavour.plus.levels) :=
    .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨hfin, hidx⟩ := hasFiniteIndex_and_index_eq_folded H fun v => by
    rw [hδ, LinearMap.zero_apply]
  have := Fintype.ofFinite (univ : Set D.Generator)
  rw [hδ, LinearMap.range_zero, finrank_bot, Nat.cast_zero, add_zero, LinearMap.ker_zero,
    finrank_top, Module.finrank_finsupp_self] at hidx
  have hcard : Fintype.card (univ : Set D.Generator) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨x₀, trivial⟩, fun _ => Subsingleton.elim _ _⟩
  rw [towerCount_eq hV,
    ← variableIndex_congr e hfin (variableHasFiniteIndex_totalPlus hV)]
  exact hidx.trans (by rw [hcard, Nat.cast_one])

end FurtherProofs.DInvariant.FloerTheory.LargeSurgery
