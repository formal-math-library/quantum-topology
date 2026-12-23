/-
Surface decomposition on a pair of diagrams without generators.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Proofs.Clause

/-!
# The pair without generators

A diagram without generators has the trivial group as a group of its capped systems, and its
outer sums are trivial.  So the count on a pair of diagrams asks for a nice picture only: without
generators on the diagram there are none on the decomposed one.

## Main results

* `FarFloer.Sutured.hasCappedGroup_punit_of_isEmpty`: no generators, trivial capped group.
* `FarFloer.Sutured.count_of_nicePicture`: the count on nice pictures is enough.
-/

open scoped Manifold ContDiff DirectSum
open Set Sutured HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}

/-- A diagram without generators has the trivial group as a group of its capped systems. -/
theorem hasCappedGroup_punit_of_isEmpty {D : BalancedDiagram γ} [IsEmpty D.Generator] :
    HasCappedGroup PUnit D := by
  refine ⟨fun h => ?_, fun h => ⟨∅, isCompact_empty, fun C _ _ A => ?_⟩⟩
  · obtain ⟨hu⟩ := D.nonempty_unique_generator_of_size_eq_zero h
    exact IsEmpty.elim ‹IsEmpty D.Generator› hu.default
  · obtain ⟨oC⟩ := Based.nonempty_systems A
    refine ⟨oC, univ, IsGδ.univ, dense_univ, fun J _ => ?_⟩
    have : IsEmpty (Based.cappedDiagram C h).Generator := C.generatorEquiv.symm.isEmpty
    have : Subsingleton (Based.hatGroup oC J) := (Submodule.mkQ_surjective _).subsingleton
    let : Unique (Based.hatGroup oC J.1) := uniqueOfSubsingleton 0
    exact ⟨AddEquiv.ofUnique⟩

/-- The outer sums of a diagram without generators are trivial. -/
theorem subsingleton_outerSum (S : DecomposingSurface γ) {D : BalancedDiagram γ}
    [Nonempty D.Surface] [IsEmpty D.Generator]
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (J : T.Path) (or : T.Orientations) :
    Subsingleton (OuterSum S T J or) := by
  have : ∀ s : {s : γ.Spinc // S.IsOuter s}, Subsingleton (T.spincHomology J or s.1) :=
    fun s => (Submodule.mkQ_surjective _).subsingleton
  exact ⟨fun a b => DFinsupp.ext fun s => Subsingleton.elim _ _⟩

/-- **The count on nice pictures is enough** for the count on adapted pairs. -/
theorem count_of_nicePicture {D : BalancedDiagram γ} [Nonempty D.Surface]
    {C : SurfaceCut D.Surface} {S₁ : DecomposingSurface γ}
    (hpic : Nonempty D.Generator → Nonempty (D.NicePicture C))
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (or : T.Orientations)
    {D' : BalancedDiagram γ'} (hd : D'.size = D.size) (e : D'.Surface ≃ₜ C.Decomposed)
    (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
    (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))
    (h : D.NicePicture C → ∃ (G : Type) (_ : AddCommGroup G), HasCappedGroup G D' ∧
      T.HoldsForGenericPath fun J => Nonempty (G ≃+ OuterSum S₁ T J or)) :
    ∃ (G : Type) (_ : AddCommGroup G), HasCappedGroup G D' ∧
      T.HoldsForGenericPath fun J => Nonempty (G ≃+ OuterSum S₁ T J or) := by
  by_cases hgen : Nonempty D.Generator
  · exact (hpic hgen).elim h
  have : IsEmpty D.Generator := not_nonempty_iff.1 hgen
  have := BalancedDiagram.isEmpty_generator_of_decomposed hd e hel heu
  refine ⟨PUnit, inferInstance, hasCappedGroup_punit_of_isEmpty,
    SurfaceFloerData.holdsForGenericPath_of_forall fun J => ?_⟩
  have := subsingleton_outerSum S₁ J or
  let : Unique (OuterSum S₁ T J or) := uniqueOfSubsingleton 0
  exact ⟨AddEquiv.ofUnique⟩

end FarFloer.Sutured

end
