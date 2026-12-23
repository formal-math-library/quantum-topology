import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.DiagramTransport

/-!
# Invariance from invariance for one manifold

If any two admissible diagrams of one oriented manifold and one `Spin^c` structure have their
systems of orientations matched with isomorphic homologies, then the same holds for the diagrams
of diffeomorphic manifolds, the second one being carried back along the diffeomorphism.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.exists_linearEquiv_homology_of_one_manifold`: the
  reduction. -/

open scoped Manifold ContDiff Polynomial

open FloerAnalysis (pushforwardDiagram)

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

/-- The invariance for two diagrams `D`, `D'` of one manifold: the systems of orientations of the
first have the torsor property, they are matched with those of the second keeping differences,
with isomorphic homologies for generic paths, and equivalent ones give isomorphic homologies. -/
def InvariantOnOneManifold {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D D' : AnalyticDiagram o) (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) : Prop :=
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
          AnalyticDiagram.HasOrientationDifference (match' or) (match' or₂) (D'.spinGenerators s)
            δ) ∧
      D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' =>
          Nonempty (D.homology J f (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
            D'.homology J' f (D'.spinGenerators s)) ∧
          ∀ or : D.Orientations,
            Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
              D'.integralHomology (match' or) J' f (D'.spinGenerators s))) ∧
    ∀ or or₂ : D.Orientations, D.AreEquivalent or or₂ (D.spinGenerators s) →
      D.HoldsForGenericPath fun J => D.HoldsForGenericPath fun J₂ =>
        Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
          D.integralHomology or₂ J₂ f (D.spinGenerators s))

/-- **Invariance from invariance for one manifold.** -/
theorem exists_linearEquiv_homology_of_one_manifold
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}
    (hs : FloerAnalysis.IsCarriedBy Φ s s') {f : Flavour}
    {D : AnalyticDiagram o} {D' : AnalyticDiagram o'} (hg' : 0 < D'.genus)
    (hf' : D'.IsAdmissibleFor f s')
    (h : ∀ D₂ : AnalyticDiagram o, 0 < D₂.genus → D₂.IsAdmissibleFor f s →
      InvariantOnOneManifold D D₂ f s) :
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
          D.integralHomology or₂ J₂ f (D.spinGenerators s)) := by
  have hΨ := hΦ.diffeomorph_symm
  have hs' := FloerAnalysis.IsCarriedBy.symm Φ hs
  obtain ⟨hne, htor, ⟨m, hm, hiso⟩, heq⟩ := h (pushforwardDiagram D' Φ.symm hΨ) hg'
    (FloerAnalysis.isAdmissibleFor_pushforwardDiagram hf' Φ.symm hΨ hs')
  rw [FloerAnalysis.spinGenerators_pushforwardDiagram D' Φ.symm hΨ hs'] at hm hiso
  refine ⟨hne, htor, ⟨m, fun hn or or₂ δ hd => ?_, hiso⟩, heq⟩
  exact FloerAnalysis.hasOrientationDifference_of_pushforwardDiagram Φ.symm hΨ (hm hn or or₂ δ hd)

end FurtherProofs.DInvariant.HeegaardFloer

end
