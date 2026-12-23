/-
Isomorphisms that preserve peripheral structures, in the proofs and in the library.
-/
import Canon.Bridge.Proofs.Manifold.Peripheral
import Canon.Topology.ThreeManifold.PeripheralStructure

/-!
# Peripheral structures of 3-manifold groups, in the proofs and in the library

`Canon.PreservesPeripheralStructure φ` asks that the isomorphism `φ` of fundamental groups carries
the set of peripheral classes of the one manifold onto that of the other;
`MulEquiv.RespectsPeripheralStructure φ` asks that it matches the two sets bijectively.  The
boundary points are those without a Euclidean chart for the former, and those that some chart into
the half-space sends to its bounding plane for the latter.

## Main statements

* `Published2.Links.ThreeManifold.preservesPeripheralStructure_iff_respectsPeripheralStructure`:
  between 3-manifolds with boundary the two notions agree.
* `Published2.Links.ThreeManifold.exists_respectsPeripheralStructure_not_preserves`: between
  spaces that are no 3-manifolds they can differ.
-/

open Set

namespace Published2.Links.ThreeManifold

/-- Between topological 3-manifolds with boundary, an isomorphism of fundamental groups preserves
the peripheral structures in the sense of the proofs exactly when it respects them in the official
sense. -/
theorem preservesPeripheralStructure_iff_respectsPeripheralStructure {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hN : TopManifold.IsTopologicalManifold 3 N) {x : M} {y : N}
    (φ : FundamentalGroup N y ≃* FundamentalGroup M x) :
    Canon.PreservesPeripheralStructure φ ↔ φ.RespectsPeripheralStructure := by
  rw [Canon.preservesPeripheralStructure_iff hM hN]
  refine ⟨fun h => ?_, fun h => h.image_eq⟩
  rw [MulEquiv.RespectsPeripheralStructure, ← h]
  exact ((Subgroup.map_injective φ.injective).image_injective.injOn).bijOn_image

/-- A single point has no chart into a connected space with more than one point, when the points
of that space are closed. -/
private theorem source_eq_empty {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [Nontrivial X]
    [T1Space X] (e : OpenPartialHomeomorph Unit X) : e.source = ∅ := by
  by_contra h
  obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 h
  refine not_isOpen_singleton (e u) ?_
  rw [← image_singleton, ← subsingleton_of_subsingleton.eq_singleton_of_mem hu,
    e.image_source_eq_target]
  exact e.open_target

/-- The hypothesis that both spaces are 3-manifolds cannot be dropped.  A single point has no chart
at all, so it is a boundary point of itself in the sense of the proofs and none in the official
sense; the isomorphism from its group to that of Euclidean space respects the official structures
and does not preserve those of the proofs. -/
theorem exists_respectsPeripheralStructure_not_preserves :
    ∃ φ : FundamentalGroup Unit () ≃* FundamentalGroup (EuclideanSpace ℝ (Fin 3)) 0,
      φ.RespectsPeripheralStructure ∧ ¬ Canon.PreservesPeripheralStructure φ := by
  have : Nontrivial (EuclideanHalfSpace 3) :=
    ⟨0, ⟨EuclideanSpace.single 0 1, by simp⟩, fun h =>
      zero_ne_one ((congrArg (fun v : EuclideanHalfSpace 3 => v.1 0) h).trans (by simp))⟩
  have hE : TopManifold.boundary 3 (EuclideanSpace ℝ (Fin 3)) = ∅ :=
    eq_empty_of_forall_notMem fun v =>
      TopManifold.notMem_boundary_of_mem_source (OpenPartialHomeomorph.refl _) (mem_univ v)
  have hP : TopManifold.boundary 3 Unit = ∅ :=
    eq_empty_of_forall_notMem fun u ⟨Φ, hu, _⟩ => notMem_empty u (source_eq_empty Φ ▸ hu)
  have hs : ∀ (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (x : X),
      Subsingleton (FundamentalGroup X x) := fun X _ _ x =>
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient x x))
  have := hs Unit ()
  have := hs (EuclideanSpace ℝ (Fin 3)) 0
  refine ⟨⟨⟨fun _ => 1, fun _ => 1, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
    fun _ _ => Subsingleton.elim _ _⟩, ?_, fun h => ?_⟩
  · simp [MulEquiv.RespectsPeripheralStructure, FundamentalGroup.peripheralStructureB,
      FundamentalGroup.peripheralClassesB, hE, hP]
  · obtain ⟨⟨v, hv⟩, -⟩ := h.le ⟨_, ⟨⟨(), fun ⟨e, he⟩ => notMem_empty ()
      (source_eq_empty e ▸ he)⟩, Joined.refl _, rfl⟩, rfl⟩
    exact hv ⟨OpenPartialHomeomorph.refl _, mem_univ v⟩

end Published2.Links.ThreeManifold
