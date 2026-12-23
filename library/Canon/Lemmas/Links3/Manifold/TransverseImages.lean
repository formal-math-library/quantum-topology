import Canon.Lemmas.Links3.Manifold.EmbeddedRange
import Canon.Published3.Manifold.TransverseSurfaces

/-!
# Transverse submanifolds given by embeddings

Transverse submanifolds are defined as subsets with a smooth structure that is not fixed.  For the
images of two embeddings the condition is that the differentials of the embeddings span the tangent
space at every common point, so the structure does not matter.

## Main results

* `Published3.areTransverseSurfaces_range_iff`
* `Published3.areTransverseSurfaces_range_iff_of_boundaryless`
* `Published3.AreTransverseSurfaces.change_model`
-/

open Function Set
open scoped Manifold ContDiff

namespace Published3

variable {E EA EB H HA HB : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace H] [TopologicalSpace HA] [TopologicalSpace HB] {IA : ModelWithCorners ℝ EA HA}
  {IB : ModelWithCorners ℝ EB HB} {I : ModelWithCorners ℝ E H} {M A B : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace A] [ChartedSpace HA A]
  [IsManifold IA ∞ A] [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-- **Submanifolds given by embeddings**: a compact manifold `A`, embedded properly by `a`, and a
closed manifold `B`, embedded in the interior by `b`, have transverse images exactly when `a` and
`b` are transverse maps. -/
theorem areTransverseSurfaces_range_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ EA]
    [FiniteDimensional ℝ EB] [CompactSpace A] [CompactSpace B] {a : A → M} {b : B → M}
    (ha : Manifold.IsEmbeddedSubmanifold IA I a) (ha' : a ⁻¹' I.boundary M = IA.boundary A)
    (hb : Manifold.IsEmbeddedSubmanifold IB I b) (hb' : IB.boundary B = ∅)
    (hbi : range b ⊆ I.interior M) :
    AreTransverseSurfaces IA IB I (range a) (range b) ↔ Manifold.Transverse IA IB I a b := by
  refine ⟨fun ⟨_, _, _, _, _, _, _, hA, hB, _, _, h⟩ =>
    transverse_of_range_eq hA hB ha hb Subtype.range_val Subtype.range_val h, fun h =>
    ⟨isCompact_range ha.isEmbedding.continuous, isCompact_range hb.isEmbedding.continuous, hbi,
      exists_structures_range ha ha' hb hb' h⟩⟩

/-- The same for closed manifolds embedded in a manifold without boundary. -/
theorem areTransverseSurfaces_range_iff_of_boundaryless [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] [CompactSpace A] [CompactSpace B]
    [BoundarylessManifold I M] [BoundarylessManifold IA A] [BoundarylessManifold IB B] {a : A → M}
    {b : B → M} (ha : Manifold.IsEmbeddedSubmanifold IA I a)
    (hb : Manifold.IsEmbeddedSubmanifold IB I b) :
    AreTransverseSurfaces IA IB I (range a) (range b) ↔ Manifold.Transverse IA IB I a b := by
  refine areTransverseSurfaces_range_iff ha ?_ hb ModelWithCorners.Boundaryless.boundary_eq_empty ?_
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty,
      ModelWithCorners.Boundaryless.boundary_eq_empty, preimage_empty]
  · rw [ModelWithCorners.interior_eq_univ]
    exact subset_univ _

/-- The dimension of a submanifold is determined by its points, if there are any. -/
theorem AreTransverseSurfaces.finrank_eq {EA' EB' HA' HB' : Type*} [NormedAddCommGroup EA']
    [NormedSpace ℝ EA'] [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HA']
    [TopologicalSpace HB'] {IA' : ModelWithCorners ℝ EA' HA'} {IB' : ModelWithCorners ℝ EB' HB'}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EA'] {S T T' : Set M}
    (h : AreTransverseSurfaces IA IB I S T) (h' : AreTransverseSurfaces IA' IB' I S T')
    (hS : S.Nonempty) : Module.finrank ℝ EA = Module.finrank ℝ EA' := by
  obtain ⟨-, -, -, _, _, _, _, hA, -⟩ := h
  obtain ⟨-, -, -, _, _, _, _, hA', -⟩ := h'
  have := hS.to_subtype
  exact finrank_eq_of_range_eq hA hA' rfl

/-- **The models matter only through their dimensions**: transverse closed submanifolds are
transverse for all other models without boundary of the same dimensions. -/
theorem AreTransverseSurfaces.change_model {EA' EB' HA' HB' : Type*} [NormedAddCommGroup EA']
    [NormedSpace ℝ EA'] [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HA']
    [TopologicalSpace HB'] {IA' : ModelWithCorners ℝ EA' HA'} {IB' : ModelWithCorners ℝ EB' HB'}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ EA'] [FiniteDimensional ℝ EB'] [IA.Boundaryless]
    [IB.Boundaryless] [IA'.Boundaryless] [IB'.Boundaryless] (LA : EA ≃L[ℝ] EA') (LB : EB ≃L[ℝ] EB')
    {S T : Set M} (h : AreTransverseSurfaces IA IB I S T) :
    AreTransverseSurfaces IA' IB' I S T := by
  obtain ⟨hS, hT, hi, _, _, _, _, hA, hB, hbA, hbB, h⟩ := h
  obtain ⟨_, _, hA'⟩ := exists_isEmbeddedSubmanifold_model (IB := IA') LA hA
  obtain ⟨_, _, hB'⟩ := exists_isEmbeddedSubmanifold_model (IB := IB') LB hB
  refine ⟨hS, hT, hi, ‹_›, ‹_›, ‹_›, ‹_›, hA', hB', ?_, ?_, ?_⟩
  · rw [hbA, ModelWithCorners.Boundaryless.boundary_eq_empty,
      ModelWithCorners.Boundaryless.boundary_eq_empty]
  · exact ModelWithCorners.Boundaryless.boundary_eq_empty
  · exact transverse_of_range_eq hA hB hA' hB' rfl rfl h

end Published3
