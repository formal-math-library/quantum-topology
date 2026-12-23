import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.Homeomorphism
import Canon.Lemmas.SimplicialComplex.OnFinsuppLink
import Canon.Other.Proofs.Manifold.Triangulation.CombinatorialManifold
import Mathlib.Data.SetLike.Fintype

/-!
# Combinatorial manifolds in two versions

For a complex `K` with finite vertex set `V`, the conditions on the links of the vertices in
`Canon.SimplicialComplex` are those that the library's official combinatorial manifolds put on the
standard realisation of `K`.

## Main results

* `Published2.Links.PiecewiseLinear.stdSimplexBoundary_eq`: the boundaries of a simplex agree.
* `Published2.Links.PiecewiseLinear.isCombinatorialSphere_iff`: combinatorial spheres agree.
* `Published2.Links.PiecewiseLinear.isCombinatorialThreeManifold_iff`: combinatorial 3-manifolds
  agree.
-/

open Set Geometry Geometry.SimplicialComplex

noncomputable section

namespace Published2.Links.PiecewiseLinear

/-- **The boundaries of a simplex agree.** The boundary of the standard simplex of dimension
`n + 1` is the standard realisation of `Canon.SimplicialComplex.simplexBoundary n`. -/
theorem stdSimplexBoundary_eq (n : ℕ) :
    stdSimplexBoundary (n + 1) = onFinsupp (𝕜 := ℝ)
      (Canon.SimplicialComplex.simplexBoundary n).toPreAbstractSimplicialComplex :=
  rfl

universe u

/-- **The combinatorial spheres agree.** A complex on a finite vertex set is a combinatorial
`n`-sphere in the sense of `Canon.SimplicialComplex` exactly when its standard realisation is
one. -/
theorem isCombinatorialSphere_iff {W : Type u} [Fintype W] [DecidableEq W] (n : ℕ)
    (L : AbstractSimplicialComplex W) :
    Canon.SimplicialComplex.IsCombinatorialSphere n L ↔
      (onFinsupp (𝕜 := ℝ) L.toPreAbstractSimplicialComplex).IsCombinatorialSphere n :=
  nonempty_plHomeomorph_iff L (Canon.SimplicialComplex.simplexBoundary n)

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The link of a vertex, as a complex on the neighbours of the vertex, is piecewise linearly
homeomorphic to the link of the vertex in the standard realisation. -/
theorem nonempty_plEquiv_vertexLink (K : AbstractSimplicialComplex V) (v : V) :
    Nonempty (PLEquiv
      (onFinsupp (𝕜 := ℝ)
        (Canon.SimplicialComplex.vertexLink K v).toPreAbstractSimplicialComplex)
      ((onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).link {Finsupp.single v 1})) := by
  classical
  refine PreAbstractSimplicialComplex.nonempty_plEquiv_of_image (Set.toFinite _)
    (fun w => Finsupp.single w.1 1) _ ?_ ?_
  · exact fun w _ w' _ h => Subtype.ext (single_one_injective h)
  have himg : ∀ s : Finset (Canon.SimplicialComplex.linkVertices K {v}),
      s.image (fun w => Finsupp.single w.1 (1 : ℝ)) =
        (s.map (Function.Embedding.subtype _)).image fun i => Finsupp.single i (1 : ℝ) := by
    intro s
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  have hlink : ∀ u : Finset V, u.image (fun i => Finsupp.single i (1 : ℝ)) ∈
      ((onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).link {Finsupp.single v 1}).faces ↔
        u ∈ K.faces ∧ v ∉ u ∧ insert v u ∈ K.faces := fun u => by
    have h := image_single_mem_faces_link_onFinsupp_iff K.toPreAbstractSimplicialComplex {v} u
    rw [Finset.image_singleton, Finset.disjoint_singleton_left, ← Finset.insert_eq] at h
    exact h
  refine Set.ext fun t => ⟨fun ht => ?_, ?_⟩
  · obtain ⟨u, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht.1
    obtain ⟨hu, hvu, hm⟩ := (hlink u).1 ht
    have hsub : ∀ i ∈ u, i ∈ Canon.SimplicialComplex.linkVertices K {v} := fun i hi =>
      ⟨fun h => hvu (Finset.mem_singleton.1 h ▸ hi), (K.isRelLowerSet_faces hm).2 (by
        rw [Finset.pair_comm]
        exact Finset.insert_subset_insert v (Finset.singleton_subset_iff.2 hi))
        (Finset.insert_nonempty _ _)⟩
    refine ⟨u.subtype (· ∈ Canon.SimplicialComplex.linkVertices K {v}), ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces hu).1
      exact ⟨⟨i, hsub i hi⟩, Finset.mem_subtype.2 hi⟩
    · rwa [Finset.subtype_map_of_mem hsub]
    · show Finset.image _ _ = _
      rw [himg, Finset.subtype_map_of_mem hsub]
  · rintro ⟨s, ⟨hne, hs⟩, rfl⟩
    show Finset.image _ _ ∈ _
    rw [himg, hlink]
    refine ⟨(K.isRelLowerSet_faces hs).2 (Finset.subset_insert _ _) (hne.map), fun hv => ?_, hs⟩
    obtain ⟨w, -, hw⟩ := Finset.mem_map.1 hv
    exact w.2.1 (Finset.mem_singleton.2 hw)

/-- The links of the vertices of a complex on a finite vertex set are combinatorial `m`-spheres in
the sense of `Canon.SimplicialComplex` exactly when the standard realisation is a combinatorial
`(m + 1)`-manifold. -/
theorem forall_isCombinatorialSphere_vertexLink_iff (K : AbstractSimplicialComplex V)
    [∀ v, Fintype (Canon.SimplicialComplex.linkVertices K {v})] (m : ℕ) :
    (∀ v, Canon.SimplicialComplex.IsCombinatorialSphere m
        (Canon.SimplicialComplex.vertexLink K v)) ↔
      (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsCombinatorialManifold (m + 1) := by
  have key : ∀ v, Canon.SimplicialComplex.IsCombinatorialSphere m
      (Canon.SimplicialComplex.vertexLink K v) ↔
      ((onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).link
        {Finsupp.single v 1}).IsCombinatorialSphere m := fun v => by
    rw [isCombinatorialSphere_iff]
    obtain ⟨e⟩ := nonempty_plEquiv_vertexLink K v
    exact ⟨fun ⟨h⟩ => ⟨e.symm.trans h⟩, fun ⟨h⟩ => ⟨e.trans h⟩⟩
  constructor
  · refine fun h => ⟨PreAbstractSimplicialComplex.finite_faces_realisation (Set.toFinite _),
      fun x hx => ?_⟩
    obtain ⟨v, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hx
    exact (key v).1 (h v)
  · exact fun h v => (key v).2 (h.2 _
      ((single_mem_vertices_onFinsupp _ v).2 (K.singleton_mem v)))

/-- **The combinatorial 3-manifolds agree.** A complex on a finite vertex set is a combinatorial
3-manifold in the sense of `Canon.SimplicialComplex` exactly when its standard realisation is
one. -/
theorem isCombinatorialThreeManifold_iff (K : AbstractSimplicialComplex V) :
    Canon.SimplicialComplex.IsCombinatorialThreeManifold K ↔
      (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsCombinatorialManifold 3 := by
  classical exact forall_isCombinatorialSphere_vertexLink_iff K 2

/-- **The combinatorial 4-manifolds agree.** A complex on a finite vertex set is a combinatorial
4-manifold in the sense of `Canon.SimplicialComplex` exactly when its standard realisation is
one. -/
theorem isCombinatorialFourManifold_iff (K : AbstractSimplicialComplex V) :
    Canon.SimplicialComplex.IsCombinatorialFourManifold K ↔
      (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).IsCombinatorialManifold 4 := by
  classical exact forall_isCombinatorialSphere_vertexLink_iff K 3

end Published2.Links.PiecewiseLinear
