/-
Lemmas only: systems of a sutured manifold that has a diagram without circles.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Family

/-!
# Sutured manifolds with a diagram without circles

A diagram without circles has, for every path and system, the free groups on its generators of the
single structures.  So a balanced manifold with such a diagram has systems for all its admissible
diagrams and data with these groups.

## Main results

* `FurtherProofs.SuturedHomology.exists_family_of_size_eq_zero`: the systems.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer FarFloer.Sutured FurtherTheory.SuturedGraded

noncomputable section

namespace FurtherProofs.SuturedHomology

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D₀ : BalancedDiagram γ}

/-- **Systems with free groups.**  A balanced sutured manifold that has a diagram without circles
has systems for all admissible diagrams and data whose summands are, for generic paths, the free
groups on the generators of that diagram. -/
theorem exists_family_of_size_eq_zero (hγ : γ.IsBalanced) (h₀ : D₀.size = 0) :
    ∃ ors : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
        ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper), T.Orientations,
      ∀ (D : BalancedDiagram γ) [Nonempty D.Surface] (hD : D.IsAdmissible)
        (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)),
        T.HoldsForGenericPath fun J => ∀ s, Nonempty (T.spincHomology J (ors D hD T) s ≃+
          (↥{x : D₀.Generator | D₀.IsGeneratorSpinc x s} →₀ ℤ)) := by
  have hH : ∀ s, HasGroupIn {s} (ModuleCat.of ℤ (↥(generatorsIn {s} D₀) →₀ ℤ)) D₀ := fun s =>
    ⟨fun _ => ⟨AddEquiv.refl _⟩, fun h => absurd h₀ h.ne'⟩
  choose ors hors using fun (D : BalancedDiagram γ) (_ : Nonempty D.Surface)
    (hD : D.IsAdmissible) (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) =>
      exists_orientations_of_groups hγ (D₀.isAdmissible_of_size_eq_zero h₀) hH hD T
  refine ⟨fun D _ hD T => ors D ‹_› hD T, fun D _ hD T =>
    (holdsForGenericPath_forall_spinc (hors D ‹_› hD T)).mono fun J hJ s => ?_⟩
  rw [← generatorsIn_singleton]
  exact hJ s

end FurtherProofs.SuturedHomology

end
