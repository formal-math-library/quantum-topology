/-
A diagram with a nice picture, adapted to an equivalent decomposing surface.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.Proofs.FirstStage
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.Proofs.SlideAlgorithm

/-!
# Nice pictures for decompositions

The algorithm of Juhász, Theorem 6.4, started at the first stage, gives a nice picture for a
decomposing surface with the same outer structures and every property that isotopies keep, such as
its decompositions.

## Main results

* `FarFloer.Sutured.exists_nice_decomposition`.
-/

noncomputable section

open Sutured Sutured.Nice
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **Nice pictures exist.**  From a diagram adapted to a decomposing surface, with crossed edges
and a generator, an admissible one with a nice picture is adapted to a surface with the same
outer structures and every invariant property of the first. -/
theorem exists_nice_decomposition (hγ : γ.IsBalanced) {P : DecomposingSurface γ → Prop}
    (hP : IsMoveInvariant P) (D : BalancedDiagram γ) (C : SurfaceCut D.Surface)
    (S₁ : DecomposingSurface γ) (ha : D.IsAdaptedTo C S₁) (hcr : D.CrossesEdges C)
    (hgen : Nonempty D.Generator) (hS₁ : P S₁) :
    ∃ (D₂ : BalancedDiagram γ) (C₂ : SurfaceCut D₂.Surface) (S₂ : DecomposingSurface γ),
      D₂.IsAdaptedTo C₂ S₂ ∧ D₂.IsAdmissible ∧ Nonempty (D₂.NicePicture C₂) ∧
      P S₂ ∧ ∀ s, S₂.IsOuter s ↔ S₁.IsOuter s := by
  set Q : DecomposingSurface γ → Prop := fun S => P S ∧ ∀ s, S.IsOuter s ↔ S₁.IsOuter s
  have hQ : IsMoveInvariant Q := hP.and (isMoveInvariant_isOuter D.tori_eq_empty S₁.IsOuter)
  obtain ⟨F, s, hs⟩ := exists_firstStage (Q := Q) ha hcr hgen ⟨hS₁, fun _ => Iff.rfl⟩
  obtain ⟨s', hadm, hpic⟩ := exists_nicePicture_of_generator hQ hγ s hs
  exact ⟨s'.diagram, s'.cut, s'.decomposing, s'.adapted, hadm, hpic, s'.keeps.1, s'.keeps.2⟩

end FarFloer.Sutured

end
