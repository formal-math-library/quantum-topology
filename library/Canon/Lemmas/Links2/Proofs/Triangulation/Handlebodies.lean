import Canon.Lemmas.SharedLemmasB.FiniteTriangulations
import Canon.Lemmas.Links2.Proofs.BarycentricSubdivision.FaceWeight
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Complex
import Canon.Published2.Triangulation.Handlebodies

/-!
# The handlebodies of a triangulated 3-manifold

The proofs about closed triangulated 3-manifolds thicken the 1-skeleton and the dual graph of a
geometric complex.  The points of height at most one half are the official handlebodies of the
triangulation.  Every finite geometric complex agrees with a triangulation by an abstract complex,
and every triangulation with one by a geometric complex.

## Main results

* `Published2.Links.Triangulation.isCoordinates_mapDomain`: coordinates in the barycentric
  subdivision for complexes with different vertices.
* `Published2.Links.Triangulation.image_lowerThickening`: the neighbourhoods of the 1-skeleton.
* `Published2.Links.Triangulation.image_upperThickening`: the neighbourhoods of the dual graph.
-/

open Geometry SharedLemmasB.FiniteTriangulations Checks.GluedSimplices
open Published2.BarycentricSubdivision Published2.Triangulation

namespace Published2.Links.Triangulation

section Relabel

variable {V W : Type*} {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}

/-- An injective map of the vertices that takes faces to faces keeps the coordinates with respect to
the first barycentric subdivision. -/
theorem isCoordinates_mapDomain (Φ : V ↪ W) (hΦ : ∀ s ∈ K.faces, s.map Φ ∈ L.faces) {x : V →₀ ℝ}
    {c : Finset V →₀ ℝ} (h : IsCoordinates K x c) :
    IsCoordinates L (x.mapDomain Φ) (c.mapDomain (Finset.map Φ)) := by
  classical
  have hi : Function.Injective (Finset.map Φ) := Finset.map_injective Φ
  have hs : (c.mapDomain (Finset.map Φ)).support = c.support.image (Finset.map Φ) :=
    Finsupp.mapDomain_support_of_injective hi c
  refine ⟨?_, fun s => ?_, ?_, ?_⟩
  · rw [hs]
    refine ⟨h.support_mem.1.image _, fun s hs => ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      exact hΦ t (h.support_mem.2.1 t ht)
    · rw [Finset.coe_image]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ -
      exact (h.support_mem.2.2.total ha hb).imp Finset.map_subset_map.2 Finset.map_subset_map.2
  · by_cases hs : s ∈ Set.range (Finset.map Φ)
    · obtain ⟨t, rfl⟩ := hs
      rw [Finsupp.mapDomain_apply hi]
      exact h.nonneg t
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hs]
  · rw [hs, Finset.sum_image hi.injOn]
    simpa only [Finsupp.mapDomain_apply hi] using h.sum_eq_one
  · rw [hs, Finset.sum_image hi.injOn, ← h.sum_smul_centroid, ← Finsupp.lmapDomain_apply ℝ ℝ Φ,
      map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hne := (K.isRelLowerSet_faces (h.support_mem.2.1 s hs)).1
    have hc : (fun w => Finsupp.single w (1 : ℝ)) ∘ Φ =
        (Finsupp.lmapDomain ℝ ℝ Φ).toAffineMap ∘ fun v => Finsupp.single v (1 : ℝ) :=
      funext fun v => by simp
    rw [Finsupp.mapDomain_apply hi, map_smul, Finset.centroid_map, Finset.centroid_def, hc,
      ← s.map_affineCombination _ _ (s.sum_centroidWeights_eq_one_of_nonempty ℝ hne)]
    rfl

end Relabel

variable {M : Type*} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : TriangulationB M} {S : SpaceTriangulation M E} {Φ : Fin T.numVertices → E}

/-- The barycentric coordinates of a point form a point of the realisation of the complex. -/
theorem barycentricCoord_mem_space (T : TriangulationB M) (x : M) :
    Finsupp.equivFunOnFinite.symm (barycentricCoord T x) ∈
      T.complex.toPreAbstractSimplicialComplex.realization.space := by
  obtain ⟨s, hs, hx, h0⟩ := Set.mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  refine (SimplicialComplex.mem_space_onFinsupp _ _).2 ⟨s, hs, fun i => hx.1 i, ?_, h0⟩
  refine Eq.trans ?_ hx.2
  exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h0 i hi

/-- A point of the polyhedron of a geometric complex is the combination of the vertices with the
barycentric coordinates of the corresponding point of the triangulated space. -/
theorem eq_sum_barycentricCoord (h : Agree T S Φ) (x : S.complex.Polyhedron) :
    x.1 = ∑ i, barycentricCoord T (S.homeo x) i • Φ i := by
  obtain ⟨e, he⟩ := exists_homeomorph_polyhedron h.isPlacement
  have := h.homeo_eq (T.toHomeomorph.symm (S.homeo x)) _ (he _)
  rw [T.toHomeomorph.apply_symm_apply] at this
  exact (congrArg Subtype.val (S.homeo.injective this.symm)).trans (he _)

variable [DecidableEq E]

/-- The weight of a face of the geometric complex is the coordinate at its barycentre. -/
theorem faceWeight_eq (h : Agree T S Φ) (x : S.complex.Polyhedron)
    {c : Finset (Fin T.numVertices) →₀ ℝ}
    (hc : IsCoordinates T.complex.toPreAbstractSimplicialComplex
      (Finsupp.equivFunOnFinite.symm (barycentricCoord T (S.homeo x))) c) (t : Finset E) :
    Canon.faceWeight h.finite t x.1 = c.mapDomain (Finset.map ⟨Φ, h.isPlacement.1⟩) t := by
  classical
  set y := Finsupp.equivFunOnFinite.symm (barycentricCoord T (S.homeo x)) with hy
  have hc' := isCoordinates_mapDomain (L := S.complex.toPreAbstractSimplicialComplex)
    ⟨Φ, h.isPlacement.1⟩ (fun s hs => (h.isPlacement.2 _).2 ⟨s, hs, Finset.coe_map _ _⟩) hc
  have hm := exists_isCoordinates_iff.1 ⟨_, hc'⟩
  have hx : SimplicialComplex.weightedSum E (y.mapDomain Φ) = x.1 := by
    rw [SimplicialComplex.weightedSum, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    exact (eq_sum_barycentricCoord h x).symm
  rw [← hc'.coordinate_eq, ← BarycentricSubdivision.faceWeight_eq_coordinate h.finite t x.1
    fun v => ?_]
  rw [← hx]
  exact (BarycentricSubdivision.bary_weightedSum hm v).symm

variable [FiniteDimensional ℝ E]

/-- The height of a point over the 1-skeleton is one minus the sum of its coordinates at the
barycentres of the vertices and edges. -/
theorem height_lowerThickening (h : Agree T S Φ)
    (hM : Canon.IsClosedTopologicalManifold 3 S.complex.space) (x : S.complex.Polyhedron) :
    (Canon.lowerThickening h.finite hM).height x =
      1 - ∑ s with s.card ≤ 2, barycentreCoord T (S.homeo x) s := by
  classical
  obtain ⟨c, hc⟩ := exists_isCoordinates_iff.2 (barycentricCoord_mem_space T (S.homeo x))
  have hi := Finset.map_injective (⟨Φ, h.isPlacement.1⟩ : Fin T.numVertices ↪ E)
  refine (Canon.sideHeight_apply h.finite 1 _).trans (congrArg (1 - ·) ?_)
  simp only [barycentreCoord, hc.coordinate_eq]
  refine (Finset.sum_congr rfl fun t _ => faceWeight_eq h x hc t).trans ?_
  symm
  refine Finset.sum_bij_ne_zero (fun s _ _ => s.map _) (fun s hs h0 => ?_)
    (fun s _ _ t _ _ hst => hi hst) (fun t ht h0 => ?_)
    fun s _ _ => (Finsupp.mapDomain_apply hi c s).symm
  · have hs' := hc.support_mem.2.1 s (Finsupp.mem_support_iff.2 h0)
    have := (T.nonempty_of_mem s hs').card_pos
    rw [Finset.mem_filter_univ] at hs
    refine (Canon.mem_sideFaces h.finite).2
      ⟨(h.isPlacement.2 _).2 ⟨s, hs', Finset.coe_map _ _⟩, ?_⟩
    rw [Finset.card_map]
    omega
  · obtain ⟨ht, htc⟩ := (Canon.mem_sideFaces h.finite).1 ht
    obtain ⟨s, hs, hst⟩ := (h.isPlacement.2 t).1 ht
    obtain rfl : s.map ⟨Φ, h.isPlacement.1⟩ = t :=
      Finset.coe_injective ((Finset.coe_map _ _).trans hst.symm)
    rw [Finsupp.mapDomain_apply hi] at h0
    rw [Finset.card_map] at htc
    exact ⟨s, (Finset.mem_filter_univ _).2 (by omega), h0, rfl⟩

/-- **The neighbourhoods of the 1-skeleton agree.** For every triangulation of a closed 3-manifold,
given by an abstract complex `T` and by a geometric complex `S`, the points of height at most one
half for `lowerThickening` of the polyhedron of `S` form the lower handlebody of `T`. -/
theorem image_lowerThickening (h : Agree T S Φ)
    (hM : Canon.IsClosedTopologicalManifold 3 S.complex.space) :
    S.homeo '' {x | (Canon.lowerThickening h.finite hM).height x ≤ 1 / 2} = lowerHandlebody T := by
  ext m
  obtain ⟨x, rfl⟩ := S.homeo.surjective m
  rw [S.homeo.injective.mem_set_image, lowerHandlebody, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    height_lowerThickening h hM x]
  constructor <;> intro <;> linarith

/-- **The neighbourhoods of the dual graph agree.** The points of height at most one half for
`upperThickening` of the polyhedron of `S` form the upper handlebody of `T`. -/
theorem image_upperThickening (h : Agree T S Φ)
    (hM : Canon.IsClosedTopologicalManifold 3 S.complex.space) :
    S.homeo '' {x | (Canon.upperThickening h.finite hM).height x ≤ 1 / 2} = upperHandlebody T := by
  ext m
  obtain ⟨x, rfl⟩ := S.homeo.surjective m
  have hsum : ∑ s with s.card ≤ 2, barycentreCoord T (S.homeo x) s +
      ∑ s with 3 ≤ s.card, barycentreCoord T (S.homeo x) s = 1 := by
    obtain ⟨c, hc⟩ := exists_isCoordinates_iff.2 (barycentricCoord_mem_space T (S.homeo x))
    simp only [barycentreCoord, hc.coordinate_eq]
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => s.card ≤ 2) c
    simp only [not_le] at this
    exact this.trans ((Finsupp.sum_fintype c (fun _ a => a) fun _ => rfl).symm.trans hc.sum_eq_one)
  have hx := (Canon.upperThickening_height h.finite hM x).trans
    (congrArg (1 - ·) (height_lowerThickening h hM x))
  rw [S.homeo.injective.mem_set_image, upperHandlebody, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hx]
  constructor <;> intro <;> linarith

end Published2.Links.Triangulation
