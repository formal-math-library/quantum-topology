/-
Two independent generic paths in place of nested ones.
-/
import Canon.Lemmas.Sutured.GenericPaths

/-!
# Independent generic choices

For two diagrams, groups that are isomorphic for a generic path on the first and, for each such,
a generic path on the second are isomorphic for two independently generic paths: the dense sets
of paths may be taken one for each diagram.

## Main results

* `FarFloer.Sutured.holdsForGenericPath_nested_iff`.
-/

open scoped Manifold ContDiff
open Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}
  {D : BalancedDiagram γ} [Nonempty D.Surface] {D' : BalancedDiagram γ'} [Nonempty D'.Surface]
  {T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)}
  {T' : SurfaceFloerData (Set.range ∘ D'.lower) (Set.range ∘ D'.upper)}

/-- For an equivalence relation, a value at a generic path of the first data is related, for a
generic path of the second data that may depend on the first, to the value there exactly when
there are two generic properties, one for each, on which all values are related. -/
theorem holdsForGenericPath_nested_iff {X : Type*} {r : X → X → Prop} (hr : Equivalence r)
    (f : T.Path → X) (g : T'.Path → X) :
    (T.HoldsForGenericPath fun J => T'.HoldsForGenericPath fun J' => r (f J) (g J')) ↔
      ∃ (P : T.Path → Prop) (P' : T'.Path → Prop), T.HoldsForGenericPath P ∧
        T'.HoldsForGenericPath P' ∧ ∀ J J', P J → P' J' → r (f J) (g J') := by
  constructor
  · intro h
    obtain ⟨J₀, h₀, -⟩ := h.exists_and h
    refine ⟨fun J => r (f J) (f J₀), fun J' => r (f J₀) (g J'), h.mono fun J hJ => ?_, h₀,
      fun J J' hJ hJ' => hr.trans hJ hJ'⟩
    obtain ⟨J', h1, h2⟩ := hJ.exists_and h₀
    exact hr.trans h1 (hr.symm h2)
  · rintro ⟨P, P', hP, hP', h⟩
    exact hP.mono fun J hJ => hP'.mono fun J' hJ' => h J J' hJ hJ'

/-- In particular isomorphic homology for nested generic paths is isomorphic homology for
independently generic ones. -/
theorem holdsForGenericPath_homology_nested_iff (or : T.Orientations) (or' : T'.Orientations)
    (G : Set D.Generator) (G' : Set D'.Generator) :
    (T.HoldsForGenericPath fun J => T'.HoldsForGenericPath fun J' =>
        Nonempty (T.homology J or G ≃+ T'.homology J' or' G')) ↔
      ∃ (P : T.Path → Prop) (P' : T'.Path → Prop), T.HoldsForGenericPath P ∧
        T'.HoldsForGenericPath P' ∧ ∀ J J', P J → P' J' →
          Nonempty (T.homology J or G ≃+ T'.homology J' or' G') :=
  holdsForGenericPath_nested_iff (X := ModuleCat ℤ) (r := fun A B => Nonempty (A ≃+ B))
    ⟨fun A => ⟨AddEquiv.refl A⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩
    (fun J => T.homology J or G) fun J' => T'.homology J' or' G'

end FarFloer.Sutured
