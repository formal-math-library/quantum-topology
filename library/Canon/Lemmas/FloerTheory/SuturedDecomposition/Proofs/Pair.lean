/-
The pair of diagrams on which surface decomposition counts.
-/
import Canon.Bridge.Proofs.Sutured.Decomposition.OnePair
import Canon.Bridge.Proofs.Sutured.GoodSurface.GoodFromNice
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Proofs.Assembly

/-!
# One pair of diagrams for a nice surface

A nice surface has a good one with the same decomposition and outer structures.  Adapted
diagrams of good surfaces, nice pictures on adapted diagrams that cross the edges, and decomposed
diagrams then give an admissible adapted diagram with a nice picture, when it has generators,
together with the admissible diagram of the decomposed manifold on its decomposed surface.

## Main results

* `FarFloer.Sutured.exists_countedPair`: the pair.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {S : DecomposingSurface γ}

/-- **One pair.**  A nice surface gives an admissible diagram adapted to a surface with the same
outer structures, a nice picture on it if it has generators, and the decomposed diagram.  The
surface has the property `P` that the steps keep. -/
theorem exists_countedPair [Nonempty M] (hγ : γ.IsBalanced) (hγ' : γ'.IsBalanced) (hS : S.IsNice)
    (hdec : S.IsDecomposition γ') {P : DecomposingSurface γ → Prop}
    (hadapted : Nonempty M → ∀ S' : DecomposingSurface γ, S'.IsGood → S'.IsDecomposition γ' →
      ∃ (D : BalancedDiagram γ) (C : SurfaceCut D.Surface) (S₁ : DecomposingSurface γ),
        Nonempty D.Surface ∧ D.IsAdmissible ∧ D.IsAdaptedTo C S₁ ∧ D.CrossesEdges C ∧
        P S₁ ∧ ∀ s, S₁.IsOuter s ↔ S'.IsOuter s)
    (hnice : ∀ (D : BalancedDiagram γ) (C : SurfaceCut D.Surface) (S₁ : DecomposingSurface γ),
      D.IsAdaptedTo C S₁ → D.IsAdmissible → D.CrossesEdges C → Nonempty D.Generator →
      P S₁ → ∃ (D₂ : BalancedDiagram γ) (C₂ : SurfaceCut D₂.Surface)
        (S₂ : DecomposingSurface γ),
        D₂.IsAdaptedTo C₂ S₂ ∧ D₂.IsAdmissible ∧ Nonempty (D₂.NicePicture C₂) ∧
        P S₂ ∧ ∀ s, S₂.IsOuter s ↔ S₁.IsOuter s)
    (hdecomposed : ∀ (D : BalancedDiagram γ) (C : SurfaceCut D.Surface)
      (S₁ : DecomposingSurface γ), D.IsAdaptedTo C S₁ → P S₁ →
      ∃ (D' : BalancedDiagram γ') (hd : D'.size = D.size) (e : D'.Surface ≃ₜ C.Decomposed),
        MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e) ∧
        (∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k)) ∧
        ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k)) :
    ∃ (D : BalancedDiagram γ) (_ : Nonempty D.Surface) (C : SurfaceCut D.Surface)
      (S₁ : DecomposingSurface γ) (D' : BalancedDiagram γ') (_ : Nonempty D'.Surface)
      (hd : D'.size = D.size) (e : D'.Surface ≃ₜ C.Decomposed),
      D.IsAdaptedTo C S₁ ∧ D.IsAdmissible ∧ (Nonempty D.Generator → Nonempty (D.NicePicture C)) ∧
      P S₁ ∧ (∀ s, S₁.IsOuter s ↔ S.IsOuter s) ∧ MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e) ∧
      (∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k)) ∧
      (∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k)) ∧
      D'.IsAdmissible := by
  obtain ⟨S', hS', hdec', hO'⟩ := DecomposingSurface.exists_isGood hγ hS hdec
  obtain ⟨D₁, C₁, S₁, -, hD₁, ha₁, hcross, hdec₁, hO₁⟩ := hadapted inferInstance S' hS' hdec'
  obtain ⟨D₂, C₂, S₂, ha₂, hD₂, hpic, hdec₂, hO₂⟩ :
      ∃ (D₂ : BalancedDiagram γ) (C₂ : SurfaceCut D₂.Surface) (S₂ : DecomposingSurface γ),
        D₂.IsAdaptedTo C₂ S₂ ∧ D₂.IsAdmissible ∧
        (Nonempty D₂.Generator → Nonempty (D₂.NicePicture C₂)) ∧
        P S₂ ∧ ∀ s, S₂.IsOuter s ↔ S.IsOuter s := by
    by_cases hgen : Nonempty D₁.Generator
    · obtain ⟨D₂, C₂, S₂, ha₂, hD₂, hN, hdec₂, hO₂⟩ := hnice D₁ C₁ S₁ ha₁ hD₁ hcross hgen hdec₁
      exact ⟨D₂, C₂, S₂, ha₂, hD₂, fun _ => hN, hdec₂,
        fun s => (hO₂ s).trans ((hO₁ s).trans (hO' s))⟩
    · exact ⟨D₁, C₁, S₁, ha₁, hD₁, fun h => absurd h hgen, hdec₁,
        fun s => (hO₁ s).trans (hO' s)⟩
  obtain ⟨D', hd, e, he, hel, heu⟩ := hdecomposed D₂ C₂ S₂ ha₂ hdec₂
  have : Nonempty M' := DecomposingSurface.IsDecomposition.nonempty hdec
  exact ⟨D₂, D₂.nonempty_surface hγ, C₂, S₂, D', D'.nonempty_surface hγ', hd, e, ha₂, hD₂, hpic,
    hdec₂, hO₂, he, hel, heu, BalancedDiagram.isAdmissible_of_decomposed hD₂ hd e hel heu⟩

end FarFloer.Sutured

end
