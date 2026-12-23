import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Orientation.Torsor.Proofs.ConstantDomain
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.JoinedOfClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.EquivalentSystems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.StageChain

/-!
# Invariance from the invariance under one move

Admissible diagrams of one connected manifold are joined by chains over stages one move apart, two
systems of orientations differ over every class by a sign, these signs multiply and are one over
constant domains, and generators of one structure are joined by classes.  So the invariance of
Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Theorem 1.1, follows, every diagram having a system of orientations, once every step of such a
chain matches the systems with isomorphic homologies.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.invariantOnOneManifold_of_stageSteps`: one manifold.
* `FurtherProofs.DInvariant.HeegaardFloer.exists_linearEquiv_homology_of_stageSteps`: two
  diffeomorphic manifolds. -/

open scoped Manifold ContDiff Polynomial

open Set FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Orientation
  FurtherProofs.DInvariant.FloerAnalysis.Orientation

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **Invariance on one manifold from one step**: every step over stages one move apart matches
the systems of orientations with isomorphic homologies. -/
theorem invariantOnOneManifold_of_stageSteps
    (hstep : ∀ A B : AnalyticDiagram o,
      IsStageStep { carrier := Y, orientation := o.toOther } f s A B →
        HaveMatchedHomologies A B f s)
    {D D' : AnalyticDiagram o} (hg : 0 < D.genus) (hg' : 0 < D'.genus)
    (hD : D.IsAdmissibleFor f s) (hD' : D'.IsAdmissibleFor f s) :
    InvariantOnOneManifold D D' f s := by
  let M : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  have : ConnectedSpace M.carrier := inferInstanceAs (ConnectedSpace Y)
  have hsymm : ∀ A B : AnalyticDiagram o, IsStageStep M f s A B → IsStageStep M f s B A :=
    fun A B ⟨hA, hB, S, T, hS, hT, h⟩ => ⟨hB, hA, T, S, hT, hS, Or.symm h⟩
  obtain ⟨A, -, hDA, -⟩ := exists_stage_isDiagramOverStage (M := M) D hg
  refine invariantOnOneManifold_of_signRatios D
    (fun x y φ => exists_framed_operator D hg φ)
    (fun or or₂ x y φ => exists_hasSignRatio_of_analyticDiagram D hg or or₂ φ)
    (fun or or₂ x y z φ φ' ε ε' h h' => hasSignRatio_juxtapose_of_analyticDiagram D hg or or₂ h h')
    (fun or or₂ x φ F c => hasSignRatio_one_of_constant_domain D hg or or₂ φ F c)
    (fun x hx y hy => SpinClass.joined_of_mem_spinGenerators D hx hy)
    (fun A B h => ⟨hstep A B h, hstep B A (hsymm A B h)⟩)
    (reflTransGen_isStageStep (M := M) hg hg' hD hD') D.nonempty_orientations
    (hstep D D ⟨hD, hD, A, A, hDA, hDA, MOV.Stage.isStrongStep_self A⟩)

/-- **Topological invariance from one step**: the groups of two admissible diagrams of
diffeomorphic manifolds, with the systems of orientations and their torsor, from the matchings of
the steps. -/
theorem exists_linearEquiv_homology_of_stageSteps
    (hstep : ∀ A B : AnalyticDiagram o,
      IsStageStep { carrier := Y, orientation := o.toOther } f s A B →
        HaveMatchedHomologies A B f s)
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    {s' : Manifold.VectorFieldClass (𝓡 3) Y'} (hs : IsCarriedBy Φ s s')
    {D : AnalyticDiagram o} {D' : AnalyticDiagram o'} (hg : 0 < D.genus) (hg' : 0 < D'.genus)
    (hD : D.IsAdmissibleFor f s) (hD' : D'.IsAdmissibleFor f s') :
    Nonempty D.Orientations ∧
    (Set.Nonempty (α := ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
        (D.spinGenerators s) →
      (∀ or or₂ : D.Orientations, ∃! δ : C(Y, Circle) →* ℤˣ,
        AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ) ∧
      (∀ (or : D.Orientations) (δ : C(Y, Circle) →* ℤˣ), ∃ or₂ : D.Orientations,
        AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ) ∧
      ∀ or or₂ : D.Orientations, D.AreEquivalent or or₂ (D.spinGenerators s) ↔
        AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) 1) ∧
    (∃ match' : D.Orientations → D'.Orientations,
      (Set.Nonempty (α := ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
        (D.spinGenerators s) →
        ∀ (or or₂ : D.Orientations) (δ : C(Y, Circle) →* ℤˣ),
          AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ →
          AnalyticDiagram.HasOrientationDifference (match' or) (match' or₂) (D'.spinGenerators s')
            (δ.comp (ContinuousMap.compMonoidHom' ⟨Φ, Φ.continuous⟩))) ∧
      D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' =>
          Nonempty (D.homology J f (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
            D'.homology J' f (D'.spinGenerators s')) ∧
          ∀ or : D.Orientations,
            Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
              D'.integralHomology (match' or) J' f (D'.spinGenerators s'))) ∧
    ∀ or or₂ : D.Orientations, D.AreEquivalent or or₂ (D.spinGenerators s) →
      D.HoldsForGenericPath fun J => D.HoldsForGenericPath fun J₂ =>
        Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
          D.integralHomology or₂ J₂ f (D.spinGenerators s)) :=
  exists_linearEquiv_homology_of_one_manifold Φ hΦ hs hg' hD' fun _ hg₂ h₂ =>
    invariantOnOneManifold_of_stageSteps hstep hg hg₂ hD h₂

end FurtherProofs.DInvariant.HeegaardFloer

end
