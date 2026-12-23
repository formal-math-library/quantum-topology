/-
The clauses of surface decomposition for linked diagrams.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Proofs.CappedSigns
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Proofs.NoGenerators

/-!
# Surface decomposition on linked diagrams

Every system of a diagram with connected surface, or with two circles in each component that has
one, has capped signs.  So the transfer of outer sums from these diagrams to systems
with capped signs and the count on nice pictures of such systems compute the outer sums.

## Main definitions

* `FarFloer.Sutured.IsLinkedDiagram`: connected surface or two circles in each component
  that has one.

## Main results

* `FarFloer.Sutured.nonempty_outerSum_equiv_homology`: the outer sum on the outer generators.
* `FarFloer.Sutured.computesOuterSum_of_linked`: the clause on all diagrams.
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

/-- The surface is connected or every lower circle shares its component with another one. -/
abbrev IsLinkedDiagram (D : BalancedDiagram γ) : Prop :=
  ConnectedSpace D.Surface ∨ ∀ k, ∃ l, l ≠ k ∧ D.lower l 1 ∈ connectedComponent (D.lower k 1)

/-- The outer sum is the homology of the generators with outer structures. -/
theorem nonempty_outerSum_equiv_homology (S : DecomposingSurface γ) {D : BalancedDiagram γ}
    [Nonempty D.Surface] {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (J : T.Path)
    (or : T.Orientations) :
    Nonempty (OuterSum S T J or ≃+
      T.homology J or {x : D.Generator | ∃ s, D.IsGeneratorSpinc x s ∧ S.IsOuter s}) :=
  (nonempty_homology_equiv_directSum_spincHomology J or
    {x : D.Generator | ∃ s, D.IsGeneratorSpinc x s ∧ S.IsOuter s} S.IsOuter fun x _ hx =>
    ⟨fun ⟨_, ht, ho⟩ => (D.existsUnique_isGeneratorSpinc x).unique ht hx ▸ ho,
      fun ho => ⟨_, hx, ho⟩⟩).map AddEquiv.symm

/-- **Linked diagrams compute the outer sums**, given adapted diagrams, nice pictures, decomposed
diagrams, the transfer of outer sums from linked diagrams, and the count on pictures. -/
theorem computesOuterSum_of_linked (hγ : γ.IsBalanced) (hγ' : γ'.IsBalanced) (hS : S.IsNice)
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
    (htransfer : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
        IsLinkedDiagram D → ∀ (D₁ : BalancedDiagram γ) [Nonempty D₁.Surface],
      D₁.IsAdmissible → ∀ T₁ : SurfaceFloerData (range ∘ D₁.lower) (range ∘ D₁.upper),
        ∃ or₁ : T₁.Orientations, HasCappedSigns D₁ T₁ or₁ ∧
          T.HoldsForGenericPath fun J => T₁.HoldsForGenericPath fun J₁ =>
            Nonempty (OuterSum S T J or ≃+ OuterSum S T₁ J₁ or₁))
    (hcount : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface] (C : SurfaceCut D.Surface)
      (S₁ : DecomposingSurface γ), D.IsAdaptedTo C S₁ → D.IsAdmissible → D.NicePicture C →
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
        HasCappedSigns D T or → ∀ (D' : BalancedDiagram γ') [Nonempty D'.Surface]
          (hd : D'.size = D.size) (e : D'.Surface ≃ₜ C.Decomposed),
        MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e) →
        (∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k)) →
        (∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k)) →
        D'.IsAdmissible → ∃ (G : Type) (_ : AddCommGroup G), HasCappedGroup G D' ∧
          T.HoldsForGenericPath fun J => Nonempty (G ≃+ OuterSum S₁ T J or)) :
    ComputesOuterSum S γ' fun D _ _ _ => IsLinkedDiagram D :=
  computesOuterSum_of_pair (P := fun D _ _ _ => IsLinkedDiagram D)
    (Q := fun D _ T or => HasCappedSigns D T or) hγ hγ' hS hdec hadapted hnice hdecomposed
    htransfer
    fun D _ C S₁ ha hD hpic T or hQ D' _ hd e he hel heu hD' =>
      count_of_nicePicture hpic or hd e hel heu fun N =>
        hcount D C S₁ ha hD N T or hQ D' hd e he hel heu hD'

end FarFloer.Sutured

end
