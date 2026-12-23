/-
Surfaces and discs of triangles as combinatorial manifolds and balls.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Cells.SimplexCells
import Canon.Lemmas.Links2.Proofs.TriangleSurface.Complex
import Canon.Lemmas.Links2.Proofs.TriangleSurface.VertexMap
import Canon.Lemmas.SimplicialComplex.PLEquivComposition
import Canon.Lemmas.SimplicialComplex.TriangleDisc
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscImage

/-!
# Surfaces and discs of triangles are combinatorial ones

The proofs call a finite set of triangles a surface when every edge lies in at most two of them and
the triangles at each vertex are joined through edges at that vertex; it is a disc when moreover it
is connected, has a boundary edge and has Euler characteristic one.  These conditions on the pattern
of the triangles are the same as the usual ones on the complex that the triangles generate: to be a
combinatorial surface with boundary, and to be a combinatorial disc.

## Main results

* `Published2.Links.TriangleSurface.isSurface_iff`, `Published2.Links.TriangleSurface.isDisc_iff`:
  for triangles with vertices in any type.
* `Published2.Links.TriangleSurface.isCombinatorialManifoldWithBoundary_iff_isSurface` and
  `Published2.Links.TriangleSurface.isCombinatorialBall_iff_isDisc`: for triangles in a normed space
  of finite dimension.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon.TriangleSurface HandleCalculus

namespace Published2.Links.TriangleSurface

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {T : Finset (Finset E)}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] in
private theorem finite_complex (T : Finset (Finset E)) : (complex T).faces.Finite :=
  (T.finite_toSet.biUnion fun t _ => t.powerset.finite_toSet).subset fun _ ⟨_, t, ht, hs⟩ =>
    mem_iUnion₂.2 ⟨t, ht, Finset.mem_powerset.2 hs⟩

omit [FiniteDimensional ℝ E] [DecidableEq E] in
private theorem finite_faces (hK : K.toPreAbstractSimplicialComplex = complex T) :
    K.faces.Finite :=
  hK ▸ finite_complex T

omit [FiniteDimensional ℝ E] [DecidableEq E] in
private theorem mem_faces (hK : K.toPreAbstractSimplicialComplex = complex T) {s : Finset E} :
    s ∈ K.faces ↔ s.Nonempty ∧ ∃ t ∈ T, s ⊆ t :=
  iff_of_eq (congrArg (s ∈ ·) hK)

omit [FiniteDimensional ℝ E] [DecidableEq E] in
private theorem topFaces_eq (h3 : ∀ t ∈ T, t.card = 3)
    (hK : K.toPreAbstractSimplicialComplex = complex T) :
    Canon.topFaces (finite_faces hK) 2 = T := by
  ext t
  rw [Canon.mem_topFaces, mem_faces hK, ← mem_complex]
  exact ⟨fun ⟨ht, hc⟩ => (mem_complex_iff_mem h3 three_ne_zero hc).1 ht,
    fun ht => ⟨(mem_complex_iff_mem h3 three_ne_zero (h3 t ht)).2 ht, h3 t ht⟩⟩

/-- A geometric complex of triangles is a combinatorial disc exactly when its triangles form a
disc. -/
theorem isCombinatorialBall_iff_isDisc (h3 : ∀ t ∈ T, t.card = 3)
    (hK : K.toPreAbstractSimplicialComplex = complex T) : K.IsCombinatorialBall 2 ↔ IsDisc T := by
  have hT : ∀ t ∈ T, t ∈ K.faces := fun t ht =>
    (mem_faces hK).2 ((mem_complex_iff_mem h3 three_ne_zero (h3 t ht)).2 ht)
  constructor
  · intro h
    obtain ⟨j, hj, -⟩ := Canon.ShadowRow.isPLCell_of_isCombinatorialBall (finite_faces hK) h
    rw [← topFaces_eq h3 hK]
    exact (Canon.isDisc_topFaces_of_image_eq (finite_faces hK) hj.isPiecewiseAffineOn
      hj.bijOn.injOn hj.bijOn.image_eq).1
  · intro h
    obtain ⟨j, hj, -⟩ := h.exists_bijOn_plBall (g := id) (fun t ht => K.indep (hT t ht))
      fun s hs t ht => by
        simpa using K.inter_subset_convexHull (hT s hs) (hT t ht)
    have hsp : ⋃ t ∈ T, convexHull ℝ (id '' (t : Set E)) = K.space := by
      simp only [image_id]
      refine Subset.antisymm (iUnion₂_subset fun t ht => K.convexHull_subset_space (hT t ht)) ?_
      refine iUnion₂_subset fun s hs => ?_
      obtain ⟨-, t, ht, hst⟩ := (mem_faces hK).1 hs
      exact (convexHull_mono hst).trans (subset_biUnion_of_mem (u := fun t : Finset E =>
        convexHull ℝ (t : Set E)) ht)
    rw [hsp] at hj
    obtain ⟨-, p, -, hp, -⟩ := Canon.Ends.IsPLCell.exists_chart ⟨j, hj, rfl⟩
    obtain ⟨i, hi, -⟩ := Canon.ShadowRow.isPLCell_faceComplex 1
    exact isCombinatorialBall_of_bijOn (finite_faces hK) finite_faceComplex (hi.comp hp)
      (isCombinatorialBall_faceComplex _ (card_verts 2))

/-- A geometric complex of triangles is a combinatorial surface with boundary exactly when its
triangles form a surface. -/
theorem isCombinatorialManifoldWithBoundary_iff_isSurface (h3 : ∀ t ∈ T, t.card = 3)
    (hK : K.toPreAbstractSimplicialComplex = complex T) :
    K.IsCombinatorialManifoldWithBoundary 2 ↔ IsSurface T := by
  constructor
  · intro h
    rw [← topFaces_eq h3 hK]
    exact Canon.isSurface_topFaces (finite_faces hK) (HandleCalculus.isPLManifoldSet_space h)
  · intro h
    refine ⟨finite_faces hK, fun v hv => ?_⟩
    have hvT : v ∈ vertices T := singleton_mem_complex.1 ((mem_faces hK).1 hv)
    have hstar : (K.star {v}).toPreAbstractSimplicialComplex = complex (T.filter (v ∈ ·)) := by
      refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
      change s ∈ K.faces ∧ {v} ∪ s ∈ K.faces ↔ s.Nonempty ∧ ∃ t ∈ T.filter (v ∈ ·), s ⊆ t
      simp only [mem_faces hK, Finset.mem_filter, Finset.union_subset_iff,
        Finset.singleton_subset_iff]
      exact ⟨fun ⟨⟨hs, _⟩, _, t, ht, hvt, hst⟩ => ⟨hs, t, ⟨ht, hvt⟩, hst⟩,
        fun ⟨hs, t, ⟨ht, hvt⟩, hst⟩ => ⟨⟨hs, t, ht, hst⟩, hs.mono Finset.subset_union_right, t, ht,
          hvt, hst⟩⟩
    have hlink : (K.star {v}).link {v} = K.link {v} := by
      refine SimplicialComplex.ext (Set.ext fun s => ?_)
      change (s ∈ K.faces ∧ {v} ∪ s ∈ K.faces) ∧ Disjoint {v} s ∧ {v} ∪ s ∈ K.faces ∧
        {v} ∪ ({v} ∪ s) ∈ K.faces ↔ s ∈ K.faces ∧ Disjoint {v} s ∧ {v} ∪ s ∈ K.faces
      rw [← Finset.union_assoc, Finset.union_self]
      tauto
    have hball := (isCombinatorialBall_iff_isDisc (fun t ht => h3 t (Finset.mem_filter.1 ht).1)
      hstar).2 (isDisc_star h hvT)
    have := (isCombinatorialManifoldWithBoundary_sphere_or_ball (finite_faces hstar) (.inr hball)).2
      v ⟨hv, by rwa [Finset.union_self]⟩
    rwa [hlink] at this

end FiniteDimensional

section LinearImage

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [DecidableEq E] [DecidableEq F] {K : SimplicialComplex ℝ E}
  {J : E →ₗ[ℝ] F} (hJ : Function.Injective J) (hK : K.faces.Finite)
include hK

omit [DecidableEq E] in
private theorem nonempty_plEquiv_image_iff {S : SimplicialComplex ℝ G} :
    Nonempty (PLEquiv (K.imageOfInjOn J hJ.injOn) S) ↔ Nonempty (PLEquiv K S) := by
  let e : PLEquiv K (K.imageOfInjOn J hJ.injOn) := .ofLinearBijOn hK
    (finite_faces_imageOfInjOn _ _ _ hK) J (space_imageOfInjOn K J hJ.injOn ▸ hJ.injOn.bijOn_image)
  exact ⟨fun ⟨f⟩ => ⟨e.trans f⟩, fun ⟨f⟩ => ⟨e.symm.trans f⟩⟩

private theorem isCombinatorialManifoldWithBoundary_image_iff :
    (K.imageOfInjOn J hJ.injOn).IsCombinatorialManifoldWithBoundary 2 ↔
      K.IsCombinatorialManifoldWithBoundary 2 := by
  refine ⟨fun h => ⟨hK, fun v hv => ?_⟩, fun h => h.imageOfInjOn J hJ⟩
  have := h.2 (J v) ⟨{v}, hv, Finset.image_singleton _ _⟩
  rw [link_imageOfInjOn K J hJ] at this
  have hfin : (K.link {v}).faces.Finite := hK.subset fun _ hs => hs.1
  exact this.imp (nonempty_plEquiv_image_iff hJ hfin).1 (nonempty_plEquiv_image_iff hJ hfin).1

end LinearImage

section Abstract

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

/-- The complex of a set of triangles is, up to an injective linear map and an injective map of the
vertices, a complex in a space of finite dimension. -/
private theorem exists_realisation (h3 : ∀ t ∈ T, t.card = 3) :
    ∃ (K : SimplicialComplex ℝ (vertices T → ℝ)) (f : α → vertices T → ℝ)
      (J : (vertices T → ℝ) →ₗ[ℝ] (α →₀ ℝ)) (hJ : Function.Injective J),
      InjOn f (vertices T) ∧ (∀ t ∈ T.image (Finset.image f), t.card = 3) ∧
      K.toPreAbstractSimplicialComplex = complex (T.image (Finset.image f)) ∧
      onFinsupp (𝕜 := ℝ) (complex T) = K.imageOfInjOn J hJ.injOn := by
  let f : α → vertices T → ℝ := fun x v => if (v : α) = x then 1 else 0
  have hf : ∀ v : vertices T, f v = Pi.single v 1 := fun v => by
    ext w
    simp [f, Pi.single_apply]
  let J : (vertices T → ℝ) →ₗ[ℝ] (α →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ ((↑) : vertices T → α) ∘ₗ
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (vertices T)).symm.toLinearMap
  have hJ : Function.Injective J := (Finsupp.mapDomain_injective Subtype.val_injective).comp
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (vertices T)).symm.injective
  have hJf : ∀ x ∈ vertices T, J (f x) = Finsupp.single x 1 := fun x hx => by
    rw [hf ⟨x, hx⟩]
    simp [J]
  have himage : ∀ t ∈ T, ∀ u ⊆ t, (u.image f).image J = u.image fun x => Finsupp.single x 1 :=
    fun t ht u hu => by
      rw [Finset.image_image]
      exact Finset.image_congr fun x hx => hJf x (mem_vertices.2 ⟨t, ht, hu hx⟩)
  have hinj : InjOn f (vertices T) := fun x hx y hy h => by
    have := hJf x hx
    rw [h, hJf y hy] at this
    exact (Finsupp.single_left_injective one_ne_zero this).symm
  refine ⟨ofAffineIndependent (complex (T.image (Finset.image f))) ?_, f, J, hJ, hinj,
    Finset.forall_mem_image.2 fun t ht => ?_, rfl, ?_⟩
  · refine (Pi.linearIndependent_single_one (vertices T) ℝ).affineIndependent.range.mono ?_
    refine iUnion₂_subset fun s ⟨_, t', ht', hst⟩ x hx => ?_
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hst hx)
    exact ⟨⟨y, mem_vertices.2 ⟨t, ht, hy⟩⟩, (hf _).symm⟩
  · rw [Finset.card_image_of_injOn (hinj.mono fun x hx => mem_vertices.2 ⟨t, ht, hx⟩), h3 t ht]
  · refine SimplicialComplex.ext (Set.ext fun s => ⟨?_, ?_⟩)
    · rintro ⟨u, ⟨hu, t, ht, hut⟩, rfl⟩
      exact ⟨u.image f, ⟨hu.image f, _, Finset.mem_image_of_mem _ ht,
        Finset.image_subset_image hut⟩, himage t ht u hut⟩
    · rintro ⟨_, ⟨hu, t', ht', hst⟩, rfl⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 ht'
      obtain ⟨u, hut, rfl⟩ := Finset.subset_image_iff.1 hst
      exact ⟨u, ⟨Finset.image_nonempty.1 hu, t, ht, hut⟩, (himage t ht u hut).symm⟩

/-- **Surfaces.** A finite set `T` of finite sets is a surface exactly when its members have three
elements each and the complex that they generate is a combinatorial surface with boundary: the link
of each vertex is piecewise linearly homeomorphic to a circle or to a segment. -/
theorem isSurface_iff : IsSurface T ↔ (∀ t ∈ T, t.card = 3) ∧
    (onFinsupp (𝕜 := ℝ) (complex T)).IsCombinatorialManifoldWithBoundary 2 := by
  refine (and_iff_right_of_imp IsSurface.card_eq).symm.trans (and_congr_right fun h3 => ?_)
  obtain ⟨K, f, J, hJ, hf, h3', hK, h⟩ := exists_realisation h3
  rw [h, isCombinatorialManifoldWithBoundary_image_iff hJ (finite_faces hK),
    isCombinatorialManifoldWithBoundary_iff_isSurface h3' hK, isSurface_image_iff hf]

/-- **Discs.** A finite set `T` of finite sets is a disc exactly when its members have three
elements each and the complex that they generate is piecewise linearly homeomorphic to a
triangle. -/
theorem isDisc_iff : IsDisc T ↔ (∀ t ∈ T, t.card = 3) ∧
    (onFinsupp (𝕜 := ℝ) (complex T)).IsCombinatorialBall 2 := by
  refine (and_iff_right_of_imp fun h => h.card_eq).symm.trans (and_congr_right fun h3 => ?_)
  obtain ⟨K, f, J, hJ, hf, h3', hK, h⟩ := exists_realisation h3
  rw [h, IsCombinatorialBall, nonempty_plEquiv_image_iff hJ (finite_faces hK),
    ← isDisc_image_iff hf, ← isCombinatorialBall_iff_isDisc h3' hK, IsCombinatorialBall]

end Abstract

end Published2.Links.TriangleSurface
