/-
The outer sums as groups of the decomposed manifold.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Splitting
import Canon.Lemmas.Sutured.SpincSummand
import Canon.Sutured.DecomposingSurface
import Canon.Sutured.Floer.Proofs.BalancedPathIndependence
import Canon.Sutured.Floer.Proofs.DetectionAssembly

/-!
# Surface decomposition: the outer sum as a group of the decomposed manifold

Suppose that for the systems of a class `P` on the admissible diagrams of `(M, γ)` every diagram
of `(M', γ')` has a system that computes the sum of the outer summands.  Then that sum is a group
`SFH(M', γ')`.  An empty balanced sutured manifold has the integers as homology.

## Main definitions

* `FarFloer.Sutured.ComputesOuterSum`: the clause on all diagrams of the decomposed manifold.

## Main results

* `FarFloer.Sutured.isSFH_int_of_isEmpty`: the homology of the empty manifold.
* `FarFloer.Sutured.ComputesOuterSum.exists_isSFH_equiv_directSum`: the sum is a group of `γ'`.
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
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}

/-- An empty sutured manifold that is balanced has the integers as sutured Floer homology. -/
theorem isSFH_int_of_isEmpty [IsEmpty M] (hγ : γ.IsBalanced) : γ.IsSFH ℤ := by
  obtain ⟨D, hD, -⟩ := hγ.exists_admissibleDiagram
  have : IsEmpty D.Surface := ⟨fun p => IsEmpty.false (D.inclusion p)⟩
  exact ⟨D, hD, Or.inl ⟨this, nonempty_free_generator_equiv_int D⟩⟩

/-- For each system of the class `P` on an admissible diagram of `(M, γ)`, every admissible
diagram of `(M', γ')` with data has a system whose homology is the sum of the outer summands for
generic paths. -/
def ComputesOuterSum (S : DecomposingSurface γ) (γ' : SuturedManifold o')
    (P : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface]
      (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)), T.Orientations → Prop) : Prop :=
  ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
    ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations), P D T or →
    ∀ (D' : BalancedDiagram γ') [Nonempty D'.Surface], D'.IsAdmissible →
    ∀ T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper),
      ∃ or' : T'.Orientations,
        T.HoldsForGenericPath fun J => T'.HoldsForGenericPath fun J' =>
          Nonempty (T'.homology J' or' univ ≃+
            ⨁ s : {s : γ.Spinc // S.IsOuter s}, T.spincHomology J or s.1)

namespace ComputesOuterSum

variable {S : DecomposingSurface γ}
  {P : ∀ (D : BalancedDiagram γ) [Nonempty D.Surface]
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)), T.Orientations → Prop}

/-- **The outer sum is a group of the decomposed manifold**: for a system of the class it is, for
generic paths, one sutured Floer homology of `(M', γ')`. -/
theorem exists_isSFH_equiv_directSum (h : ComputesOuterSum S γ' P) (hdec : S.IsDecomposition γ')
    (hγ' : γ'.IsBalanced) (D : BalancedDiagram γ) [Nonempty D.Surface] (hD : D.IsAdmissible)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations)
    (hP : P D T or) :
    ∃ (A : Type) (_ : AddCommGroup A), γ'.IsSFH A ∧
      T.HoldsForGenericPath fun J =>
        Nonempty (A ≃+ ⨁ s : {s : γ.Spinc // S.IsOuter s}, T.spincHomology J or s.1) := by
  have : Nonempty M := ⟨D.inclusion (Classical.arbitrary _)⟩
  obtain ⟨D', hD', hne⟩ := hγ'.exists_admissibleDiagram
  have := hne (DecomposingSurface.IsDecomposition.nonempty hdec)
  obtain ⟨T'⟩ := D'.nonempty_surfaceFloerData
  obtain ⟨or', h'⟩ := h D hD T or hP D' hD' T'
  obtain ⟨A, hA, hAgen⟩ := hasPathIndependence_balanced γ' D' hD' T' or'
  refine ⟨A, hA, ⟨D', hD', Or.inr ⟨inferInstance, T', or', hAgen⟩⟩, h'.mono fun J hJ => ?_⟩
  obtain ⟨J', ⟨e⟩, ⟨e'⟩⟩ := hAgen.exists_and hJ
  exact ⟨e.symm.trans e'⟩

end ComputesOuterSum

end FarFloer.Sutured

end
