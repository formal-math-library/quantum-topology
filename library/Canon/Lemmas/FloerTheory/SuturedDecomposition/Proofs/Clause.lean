/-
The surface decomposition clause on all diagrams from one pair of diagrams.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Proofs.Assembly
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Proofs.Descend
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Proofs.Pair

/-!
# From one pair of diagrams to all of them

A nice surface has a good one with the same decomposition and outer structures, an adapted
diagram that crosses the edges, a nice picture on it and the decomposed diagram.  Suppose that a
system of the class `P` carries its outer sum to every diagram as that of a system of the class
`Q`, that on the pair such a sum is a group of capped systems of the decomposed diagram.  As
such a group reaches every diagram, every diagram of the decomposed manifold then computes the
outer sums.

## Main results

* `FarFloer.Sutured.computesOuterSum_of_pair`: one pair of diagrams suffices.
-/

open scoped Manifold ContDiff DirectSum
open Set Sutured HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {S : DecomposingSurface γ}

/-- The sum of the outer summands of a system for one path. -/
abbrev OuterSum (S : DecomposingSurface γ) {D : BalancedDiagram γ} [Nonempty D.Surface]
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (J : T.Path) (or : T.Orientations) :
    Type :=
  ⨁ s : {s : γ.Spinc // S.IsOuter s}, T.spincHomology J or s.1

/-- Surfaces with the same outer structures have the same outer sums. -/
def outerSumCongr {S₁ S₂ : DecomposingSurface γ} {D : BalancedDiagram γ} [Nonempty D.Surface]
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {J : T.Path} {or : T.Orientations}
    (h : ∀ s, S₁.IsOuter s ↔ S₂.IsOuter s) : OuterSum S₁ T J or ≃+ OuterSum S₂ T J or :=
  DirectSum.equivCongrLeft (Equiv.subtypeEquivRight h)

/-- **One pair suffices.**  The outer sums are computed on every diagram of the decomposed
manifold, given adapted diagrams, nice pictures, decomposed diagrams, the transfer of outer sums,
and the count on the pair. -/
theorem computesOuterSum_of_pair (hγ : γ.IsBalanced) (hγ' : γ'.IsBalanced) (hS : S.IsNice)
    (hdec : S.IsDecomposition γ')
    (hadapted : Nonempty M → ∀ S' : DecomposingSurface γ, S'.IsGood → S'.IsDecomposition γ' →
      ∃ (D : BalancedDiagram γ) (C : SurfaceCut D.Surface) (S₁ : DecomposingSurface γ),
        Nonempty D.Surface ∧ D.IsAdmissible ∧ D.IsAdaptedTo C S₁ ∧ D.CrossesEdges C ∧
        S₁.IsDecomposition γ' ∧ ∀ s, S₁.IsOuter s ↔ S'.IsOuter s)
    (hnice : ∀ (D : BalancedDiagram γ) (C : SurfaceCut D.Surface) (S₁ : DecomposingSurface γ),
      D.IsAdaptedTo C S₁ → D.IsAdmissible → D.CrossesEdges C → Nonempty D.Generator →
      S₁.IsDecomposition γ' → ∃ (D₂ : BalancedDiagram γ) (C₂ : SurfaceCut D₂.Surface)
        (S₂ : DecomposingSurface γ),
        D₂.IsAdaptedTo C₂ S₂ ∧ D₂.IsAdmissible ∧ Nonempty (D₂.NicePicture C₂) ∧
        S₂.IsDecomposition γ' ∧ ∀ s, S₂.IsOuter s ↔ S₁.IsOuter s)
    (hdecomposed : ∀ (D : BalancedDiagram γ) (C : SurfaceCut D.Surface)
      (S₁ : DecomposingSurface γ), D.IsAdaptedTo C S₁ → S₁.IsDecomposition γ' →
      ∃ (D' : BalancedDiagram γ') (hd : D'.size = D.size) (e : D'.Surface ≃ₜ C.Decomposed),
        MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e) ∧
        (∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k)) ∧
        ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))
    {P Q : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface]
      (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)), T.Orientations → Prop}
    (htransfer : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
        P D T or → ∀ (D₁ : BalancedDiagram γ) [Nonempty D₁.Surface], D₁.IsAdmissible →
      ∀ T₁ : SurfaceFloerData (range ∘ D₁.lower) (range ∘ D₁.upper),
        ∃ or₁ : T₁.Orientations, Q D₁ T₁ or₁ ∧
          T.HoldsForGenericPath fun J => T₁.HoldsForGenericPath fun J₁ =>
            Nonempty (OuterSum S T J or ≃+ OuterSum S T₁ J₁ or₁))
    (hcount : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface] (C : SurfaceCut D.Surface)
      (S₁ : DecomposingSurface γ), D.IsAdaptedTo C S₁ → D.IsAdmissible →
      (Nonempty D.Generator → Nonempty (D.NicePicture C)) →
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
        Q D T or → ∀ (D' : BalancedDiagram γ') [Nonempty D'.Surface] (hd : D'.size = D.size)
          (e : D'.Surface ≃ₜ C.Decomposed), MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e) →
        (∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k)) →
        (∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k)) →
        D'.IsAdmissible → ∃ (G : Type) (_ : AddCommGroup G), HasCappedGroup G D' ∧
          T.HoldsForGenericPath fun J => Nonempty (G ≃+ OuterSum S₁ T J or)) :
    ComputesOuterSum S γ' P := by
  intro D _ hD T or hP D' _ hD' T'
  have : Nonempty M := ⟨D.inclusion (Classical.arbitrary _)⟩
  obtain ⟨D₂, _, C₂, S₂, D₂', _, hd, e, ha₂, hD₂, hpic, -, hO₂, he, hel, heu, hD₂'⟩ :=
    exists_countedPair hγ hγ' hS hdec hadapted hnice hdecomposed
  obtain ⟨T₂⟩ := D₂.nonempty_surfaceFloerData
  obtain ⟨or₂, hQ, htr⟩ := htransfer D hD T or hP D₂ hD₂ T₂
  obtain ⟨G, hG, hcap, hsum⟩ := hcount D₂ C₂ S₂ ha₂ hD₂ hpic T₂ or₂ hQ D₂' hd e he hel heu hD₂'
  obtain ⟨or', hor'⟩ := exists_orientations_of_hasCappedGroup G D₂' hD₂' hcap D' hD' T'
  refine ⟨or', htr.mono fun J hJ => hor'.mono fun J' ⟨a⟩ => ?_⟩
  obtain ⟨J₂, ⟨b⟩, ⟨c⟩⟩ := hsum.exists_and hJ
  exact ⟨((a.trans b).trans (outerSumCongr hO₂)).trans c.symm⟩

end FarFloer.Sutured

end
