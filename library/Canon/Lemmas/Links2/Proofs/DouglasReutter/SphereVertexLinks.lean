import Canon.Bridge.Proofs.DouglasReutter.Pachner.Preserve
import Canon.Lemmas.Checks.Proofs.SimplexLinks

/-!
# Singular combinatorial manifolds by bistellar moves

The invariance proof of the state sum of Douglas and Reutter uses oriented complexes in which the
links of the links of the vertices come from the boundary of a tetrahedron by bistellar moves
(`DouglasReutter.SingularPachner.HasSphereVertexLinks`).  These are the oriented singular
combinatorial 4-manifolds, `PreAbstractSimplicialComplex.IsSingularCombinatorialManifold`, whose
definition asks for piecewise linear homeomorphisms instead.

## Main results

* `Published2.Links.DouglasReutter.hasSphereVertexLinks_iff`: the two conditions are equivalent.
* `Published2.Links.DouglasReutter.isCombinatorialManifold_of_hasSphereLinks`: complexes whose
  vertex links are spheres for bistellar moves are combinatorial manifolds.
-/

open Function Geometry.SimplicialComplex PreAbstractSimplicialComplex DouglasReutter.SingularPachner

namespace Published2.Links.DouglasReutter

variable {V W : Type*} [DecidableEq V] [LinearOrder W]

/-- The link of a face of the standard realisation is the realisation of the link. -/
theorem link_realization (K : PreAbstractSimplicialComplex V) (s : Finset V) :
    K.realization.link (s.image fun i => Finsupp.single i (1 : ℝ)) = (K.link s).realization := by
  refine Geometry.SimplicialComplex.ext (Set.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩)
  · obtain ⟨u, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
    obtain ⟨hu, hd, hs⟩ := (image_single_mem_faces_link_onFinsupp_iff K s u).1 ht
    exact (image_single_mem_faces_onFinsupp _ u).2
      ⟨(K.isRelLowerSet_faces hu).1, hd.symm, Finset.union_comm s u ▸ hs⟩
  · obtain ⟨u, ⟨hne, hd, hu⟩, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    exact (image_single_mem_faces_link_onFinsupp_iff K s u).2
      ⟨(K.isRelLowerSet_faces hu).2 Finset.subset_union_left hne, hd.symm,
        Finset.union_comm u s ▸ hu⟩

/-- A finite complex whose vertex links are spheres for bistellar moves, with its vertices renamed
by an injection `f`, is a combinatorial manifold. -/
theorem isCombinatorialManifold_of_hasSphereLinks {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) {f : V → W} (hf : Injective f) {n : ℕ}
    (h : Pachner.HasSphereLinks (n + 1) (Pachner.rename f (Pachner.augment K))) :
    K.realization.IsCombinatorialManifold n := by
  refine ⟨finite_faces_realisation hK, fun v' hv' => ?_⟩
  obtain ⟨s, hs, hsv⟩ := exists_image_single_eq_of_mem_faces_onFinsupp hv'
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (show s.card = 1 by
    rw [← Finset.card_image_of_injective s single_one_injective]
    exact (congrArg Finset.card hsv).trans (Finset.card_singleton _))
  have hlink : K.realization.link {v'} = (K.link {v}).realization := hsv ▸ link_realization K {v}
  have hS : Pachner.IsSphere n (Pachner.augment ((K.link {v}).map f)) := by
    have := h (f v) ⟨{v}, Or.inr hs, Finset.image_singleton f v⟩
    rwa [← Finset.image_singleton, link_image hf, ← Pachner.augment_link _ hs,
      ← Pachner.augment_map] at this
  obtain ⟨e⟩ := Checks.SimplexLinks.nonempty_plEquiv_of_isSphere hS
  obtain ⟨e'⟩ : Nonempty (PLEquiv (K.link {v}).realization ((K.link {v}).map f).realization) :=
    nonempty_plEquiv_of_injOn (hK.subset (link_le K _)) hf.injOn rfl
  cases n with
  | zero =>
    refine Set.eq_empty_of_forall_notMem fun t ht => ?_
    rw [hlink] at ht
    obtain ⟨u, hu, -⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    exact (Finset.card_pos.2 (hu.1.image f)).not_ge (hS.card_le (Or.inr ⟨u, hu, rfl⟩))
  | succ m => exact hlink ▸ ⟨e'.trans e⟩

/-- An oriented complex satisfies `DouglasReutter.SingularPachner.HasSphereVertexLinks` exactly when
it is a singular combinatorial 4-manifold in the sense of
`PreAbstractSimplicialComplex.IsSingularCombinatorialManifold`. -/
theorem hasSphereVertexLinks_iff (x : OrientedComplex) :
    HasSphereVertexLinks x ↔
      x.2.1.toPreAbstractSimplicialComplex.IsSingularCombinatorialManifold 4 := by
  refine ⟨fun h => ⟨Set.toFinite _, fun v hv => ?_⟩,
    hasSphereVertexLinks_of_isSingularCombinatorialManifold⟩
  refine isCombinatorialManifold_of_hasSphereLinks (Set.toFinite _) Fin.val_injective ?_
  rw [Pachner.augment_link _ hv, ← link_image Fin.val_injective, Finset.image_singleton]
  exact h v.val ⟨{v}, Or.inr hv, Finset.image_singleton _ v⟩

end Published2.Links.DouglasReutter
