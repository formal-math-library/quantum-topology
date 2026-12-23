import Canon.Lemmas.SpineCalculus.Moves.Weights.PointWeights
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Published2.Subcomplex
import Canon.Published2.Triangulation.Carrier
import Canon.Topology.PiecewiseLinear.Triangulated
import Canon.Triangulation.TwistedBoundary

/-!
# The weights of a point and the regions of a triangulation by glued tetrahedra

In a triangulation of a space by glued tetrahedra with different corners a point has a weight at
each vertex, and a region is a union of tetrahedra.  Several tetrahedra may have the same corners.
If the triangulation is a simplicial complex, then the weights are the barycentric coordinates with
respect to this complex, and the regions are the underlying spaces of its subcomplexes in which
every simplex is a face of a tetrahedron.

## Main results

* `Published2.Links.SpineCalculus.pointWeight_eq`: the weights are the barycentric coordinates.
* `Published2.Links.SpineCalculus.exists_isSimplicialForm_iff`: the triangulation is a simplicial
  complex exactly when the weights separate the points of the space.
* `Published2.Links.SpineCalculus.isRegion_iff`: the regions are subcomplexes.
-/

open Finset TuraevViro SpineCalculus Published2.Triangulation Published2.Subcomplex

noncomputable section

namespace Published2.Links.SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {hT : T.IsQuasiRegular}
  {S : TriangulationB M}

/-- The triangulation of `M` by glued tetrahedra is the simplicial triangulation `S`: the four
corners of each tetrahedron are vertices of `S`, and the coordinates of the tetrahedron are the
barycentric coordinates with respect to `S`. -/
def IsSimplicialForm (hT : T.IsQuasiRegular) (S : TriangulationB M) : Prop :=
  ∀ t : T.Tet, ∃ v : Fin 4 → Fin S.numVertices, ∀ (x : stdSimplex ℝ (Fin 4)) i,
    barycentricCoord S (tetMap hT t x) i = ∑ a with v a = i, x a

private theorem coord_injective (S : TriangulationB M) : Function.Injective (barycentricCoord S) :=
  Subtype.val_injective.comp S.toHomeomorph.symm.injective

private theorem coord_vertex (i j : Fin S.numVertices) :
    barycentricCoord S (S.vertex j) i = if i = j then 1 else 0 := by
  rw [barycentricCoord, TriangulationB.vertex, Homeomorph.symm_apply_apply]
  exact S.complex.vertex_apply j i

private theorem cornerPoint_eq {t : T.Tet} {v : Fin 4 → Fin S.numVertices}
    (hv : ∀ (x : stdSimplex ℝ (Fin 4)) i,
      barycentricCoord S (tetMap hT t x) i = ∑ a with v a = i, x a) (a : Fin 4) :
    cornerPoint hT t a = S.vertex (v a) := by
  refine coord_injective S (funext fun i => ?_)
  refine (hv ⟨_, single_mem_stdSimplex ℝ a⟩ i).trans ?_
  rw [coord_vertex, Finset.sum_filter]
  refine (Finset.sum_eq_single a (fun b _ hb => ?_) (by simp)).trans ?_
  · simp [hb]
  · simp [eq_comm]

/-- **The weights of a point are its barycentric coordinates.**  If a triangulation by glued
tetrahedra with different corners is a simplicial complex, then the weight of a point at a vertex is
the barycentric coordinate of the point with respect to this vertex. -/
theorem pointWeight_eq (h : IsSimplicialForm hT S) (p : M) (i : Fin S.numVertices) :
    pointWeight hT p (S.vertex i) = barycentricCoord S p i := by
  obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT p
  obtain ⟨v, hv⟩ := h t
  have hinj : Function.Injective S.vertex := fun i j hij => by
    have := coord_vertex (S := S) i j
    rw [← hij, coord_vertex, if_pos rfl] at this
    by_contra hne
    simp [hne] at this
  rw [pointWeight_tetMap, cornerWeight, hv, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cornerPoint_eq hv]
  by_cases ha : v a = i
  · rw [if_pos (congrArg S.vertex ha), if_pos ha]
  · rw [if_neg (hinj.ne ha), if_neg ha]

/-- If the weights separate the points of the space, then the triangulation is a simplicial complex:
its vertices are the corners of the tetrahedra, and the corners of a tetrahedron span a simplex. -/
private theorem exists_isSimplicialForm [T2Space M] (hT : T.IsQuasiRegular)
    (hw : Function.Injective (pointWeight hT)) : ∃ S, IsSimplicialForm hT S := by
  classical
  let V : Type _ := Set.range fun p : T.Tet × Fin 4 => cornerPoint hT p.1 p.2
  have : Finite V := Set.finite_range _
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let c (t : T.Tet) (a : Fin 4) : V := ⟨cornerPoint hT t a, (t, a), rfl⟩
  let v (t : T.Tet) (a : Fin 4) : Fin n := e (c t a)
  have hv (t : T.Tet) : Function.Injective (v t) := fun a b hab =>
    cornerPoint_injective hT t (congrArg Subtype.val (e.injective hab))
  let w (p : M) (i : Fin n) : ℝ := pointWeight hT p (e.symm i).1
  have hwt (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) (i : Fin n) :
      w (tetMap hT t x) i = ∑ a with v t a = i, x a := by
    rw [Finset.sum_filter]
    refine (pointWeight_tetMap hT t x _).trans (Finset.sum_congr rfl fun a _ => ?_)
    have : cornerPoint hT t a = (e.symm i).1 ↔ v t a = i :=
      (Subtype.ext_iff (a1 := c t a)).symm.trans e.eq_symm_apply
    by_cases ha : v t a = i
    · rw [if_pos (this.2 ha), if_pos ha]
    · rw [if_neg (mt this.1 ha), if_neg ha]
  let F : Set (Finset (Fin n)) := {s | s.Nonempty ∧ ∃ t, ∀ i ∈ s, ∃ a, v t a = i}
  have hmem (p : M) : w p ∈ ⋃ s ∈ F, AbstractSimplicialComplex.closedFace s := by
    obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT p
    refine Set.mem_biUnion (show univ.image (v t) ∈ F from ⟨by simp, t, by simp⟩) ⟨⟨?_, ?_⟩, ?_⟩
    · exact fun i => (pointWeight_mem_Icc hT _ _).1
    · simp_rw [hwt]
      rw [Finset.sum_fiberwise]
      exact x.2.2
    · intro i hi
      rw [hwt]
      exact Finset.sum_eq_zero fun a ha => (hi (by simpa using ⟨a, by simpa using ha⟩)).elim
  have : CompactSpace (GluedSpace T.side T.perm T.ideal) := compactSpace_gluedSpace _ _ _
  have : CompactSpace M := T.homeo.compactSpace
  let f (p : M) : ↥(⋃ s ∈ F, AbstractSimplicialComplex.closedFace s) := ⟨w p, hmem p⟩
  have hf : Continuous f := (continuous_pi fun i => continuous_pointWeight hT _).subtype_mk _
  have hb : Function.Bijective f := by
    refine ⟨fun p q hpq => hw (funext fun c => ?_), ?_⟩
    · by_cases hc : c ∈ Set.range fun p : T.Tet × Fin 4 => cornerPoint hT p.1 p.2
      · have := congrFun (congrArg Subtype.val hpq) (e ⟨c, hc⟩)
        simpa [f, w] using this
      · have h0 (p : M) : pointWeight hT p c = 0 := by
          obtain ⟨t, x, rfl⟩ := exists_tetMap_eq hT p
          exact pointWeight_tetMap_of_ne hT (fun a h => hc ⟨(t, a), h⟩) x
        rw [h0, h0]
    · rintro ⟨y, hy⟩
      obtain ⟨s, ⟨hs, t, ht⟩, ⟨hy0, hy1⟩, hys⟩ := Set.mem_iUnion₂.1 hy
      have hz : ∀ i ∉ univ.image (v t), y i = 0 := fun i hi => hys i fun h => hi (by
        simpa using ht i h)
      let x : stdSimplex ℝ (Fin 4) := ⟨fun a => y (v t a), fun a => hy0 _, by
        rw [← hy1, ← Finset.sum_subset (Finset.subset_univ (univ.image (v t))) fun i _ => hz i,
          Finset.sum_image fun a _ b _ => @hv t a b]⟩
      refine ⟨tetMap hT t x, Subtype.ext (funext fun i => (hwt t x i).trans ?_)⟩
      by_cases hi : ∃ a, v t a = i
      · obtain ⟨a, rfl⟩ := hi
        rw [Finset.sum_filter]
        exact (Finset.sum_eq_single a (fun b _ hb => if_neg ((hv t).ne hb)) (by simp)).trans
          (if_pos rfl)
      · rw [Finset.filter_false_of_mem fun a _ h => hi ⟨a, h⟩, Finset.sum_empty]
        exact (hz i (by simpa using hi)).symm
  let h : M ≃ₜ _ := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)
  refine ⟨⟨n, F, fun s hs => hs.1, fun s hs u hu hne => ⟨hne, ?_⟩, fun i => ⟨by simp, ?_⟩, h.symm⟩,
    fun t => ⟨v t, hwt t⟩⟩
  · obtain ⟨-, t, ht⟩ := hs
    exact ⟨t, fun i hi => ht i (hu hi)⟩
  · obtain ⟨⟨t, a⟩, ha⟩ := (e.symm i).2
    refine ⟨t, fun j hj => ⟨a, ?_⟩⟩
    rw [Finset.mem_singleton.1 hj]
    exact e.eq_symm_apply.1 (Subtype.ext ha)

/-- **Which triangulations are simplicial complexes.**  A triangulation of a Hausdorff space by
glued tetrahedra with different corners is a simplicial complex exactly when its weights separate
the points of the space. -/
theorem exists_isSimplicialForm_iff [T2Space M] (hT : T.IsQuasiRegular) :
    (∃ S, IsSimplicialForm hT S) ↔ Function.Injective (pointWeight hT) := by
  refine ⟨fun ⟨S, h⟩ p q hpq => coord_injective S (funext fun i => ?_), exists_isSimplicialForm hT⟩
  rw [← pointWeight_eq h, ← pointWeight_eq h, hpq]

section Region

variable {v : T.Tet → Fin 4 → Fin S.numVertices}
  (hv : ∀ t (x : stdSimplex ℝ (Fin 4)) i,
    barycentricCoord S (tetMap hT t x) i = ∑ a with v t a = i, x a)

/-- The hull of the basis vectors with the indices in `s`. -/
private abbrev hull (s : Finset (Fin S.numVertices)) : Set (Fin S.numVertices →₀ ℝ) :=
  convexHull ℝ ((s.image fun i => Finsupp.single i (1 : ℝ) : Finset (Fin S.numVertices →₀ ℝ)) :
    Set (Fin S.numVertices →₀ ℝ))

private theorem coord_nonneg_sum (p : M) :
    (∀ i, 0 ≤ barycentricCoord S p i) ∧ ∑ i, barycentricCoord S p i = 1 :=
  S.complex.realization_subset_stdSimplex (S.toHomeomorph.symm p).2

private theorem mem_hull {s : Finset (Fin S.numVertices)} {y : Fin S.numVertices →₀ ℝ} {p : M}
    (hy : ⇑y = barycentricCoord S p) :
    y ∈ hull s ↔ ∀ i ∉ s, barycentricCoord S p i = 0 := by
  obtain ⟨h0, h1⟩ := coord_nonneg_sum (S := S) p
  rw [Geometry.SimplicialComplex.mem_convexHull_image_single, hy]
  refine ⟨fun h => h.2.2, fun h => ⟨h0, ?_, h⟩⟩
  rw [← h1]
  exact Finset.sum_subset (Finset.subset_univ s) fun i _ => h i

private theorem exists_coord_eq {s : Finset (Fin S.numVertices)} (hs : s ∈ S.faces)
    {y : Fin S.numVertices →₀ ℝ} (hy : y ∈ hull s) : ∃ p, ⇑y = barycentricCoord S p := by
  obtain ⟨h0, h1, h⟩ := (Geometry.SimplicialComplex.mem_convexHull_image_single s y).1 hy
  have hy' : ⇑y ∈ ⋃ s ∈ S.faces, AbstractSimplicialComplex.closedFace s := by
    refine Set.mem_biUnion hs ⟨⟨h0, ?_⟩, h⟩
    rw [← h1]
    exact (Finset.sum_subset (Finset.subset_univ s) fun i _ => h i).symm
  exact ⟨S.toHomeomorph ⟨y, hy'⟩,
    (congrArg Subtype.val (S.toHomeomorph.symm_apply_apply ⟨y, hy'⟩)).symm⟩

include hv

private theorem corner_injective (t : T.Tet) : Function.Injective (v t) := fun a b hab =>
  cornerPoint_injective hT t (by rw [cornerPoint_eq (hv t), cornerPoint_eq (hv t), hab])

private theorem mem_range_tetMap {t : T.Tet} {p : M} :
    p ∈ Set.range (tetMap hT t) ↔ ∀ i ∉ univ.image (v t), barycentricCoord S p i = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ i hi
    rw [hv]
    exact Finset.sum_eq_zero fun a ha => (hi (by simpa using ⟨a, by simpa using ha⟩)).elim
  · intro hp
    obtain ⟨h0, h1⟩ := coord_nonneg_sum (S := S) p
    refine ⟨⟨fun a => barycentricCoord S p (v t a), fun a => h0 _, ?_⟩,
      coord_injective S (funext fun i => (hv t _ i).trans ?_)⟩
    · rw [← h1, ← Finset.sum_subset (Finset.subset_univ (univ.image (v t))) fun i _ => hp i,
        Finset.sum_image fun a _ b _ => @corner_injective _ _ _ _ _ _ hv t a b]
    · by_cases hi : ∃ a, v t a = i
      · obtain ⟨a, rfl⟩ := hi
        rw [Finset.sum_filter]
        exact (Finset.sum_eq_single a (fun b _ hb => if_neg ((corner_injective hv t).ne hb))
          (by simp)).trans (if_pos rfl)
      · rw [Finset.filter_false_of_mem fun a _ h => hi ⟨a, h⟩, Finset.sum_empty]
        exact (hp i (by simpa using hi)).symm

private theorem exists_subset {u : Finset (Fin S.numVertices)} (hu : u ∈ S.faces) :
    ∃ q : M, (∀ i, barycentricCoord S q i ≠ 0 ↔ i ∈ u) ∧
      ∀ t, q ∈ Set.range (tetMap hT t) → u ⊆ univ.image (v t) := by
  have hne := S.nonempty_of_mem u hu
  have hc : (0 : ℝ) < u.card := by exact_mod_cast hne.card_pos
  let y : Fin S.numVertices → ℝ := fun i => if i ∈ u then (u.card : ℝ)⁻¹ else 0
  have hy : Finsupp.equivFunOnFinite.symm y ∈ hull u := by
    refine (Geometry.SimplicialComplex.mem_convexHull_image_single _ _).2
      ⟨fun i => ?_, ?_, fun i hi => if_neg hi⟩
    · change 0 ≤ ite _ _ _
      split_ifs
      exacts [(inv_pos.2 hc).le, le_rfl]
    · refine (Finset.sum_congr rfl fun i hi => if_pos hi).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  obtain ⟨q, hq⟩ := exists_coord_eq hu hy
  have hq' (i) : barycentricCoord S q i ≠ 0 ↔ i ∈ u := by
    rw [← hq]
    change ite _ _ _ ≠ 0 ↔ _
    split_ifs with h
    · simpa [h] using hc.ne'
    · simp [h]
  exact ⟨q, hq', fun t ht i hi => by_contra fun h =>
    (hq' i).2 hi ((mem_range_tetMap hv).1 ht i h)⟩

private theorem barycentre_ne_zero (t : T.Tet) (a : Fin 4) :
    barycentricCoord S (tetMap hT t stdSimplex.barycenter) (v t a) ≠ 0 := by
  rw [hv, Finset.sum_eq_single_of_mem a (by simp) fun b hb hba =>
    (hba (corner_injective hv t (Finset.mem_filter.1 hb).2)).elim]
  exact renamePoint_barycenter_ne_zero 1 a

private theorem image_mem_faces (t : T.Tet) : univ.image (v t) ∈ S.faces := by
  obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.1
    (S.toHomeomorph.symm (tetMap hT t stdSimplex.barycenter)).2
  refine S.down_closed s hs _ (fun i hi => by_contra fun h => ?_) (by simp)
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
  exact barycentre_ne_zero hv t a (hx.2 _ h)

end Region

/-- **Regions are subcomplexes.**  If a triangulation by glued tetrahedra with different corners is
a simplicial complex, then a set of points of the space is a region exactly when the points with the
same barycentric coordinates in the geometric realisation of this complex are the underlying space
of a subcomplex, and every simplex of the complex among them is a face of a tetrahedron among
them. -/
theorem isRegion_iff (h : IsSimplicialForm hT S) (R : Set M)
    {K : Geometry.SimplicialComplex ℝ (Fin S.numVertices →₀ ℝ)}
    (hK : K = S.complex.toPreAbstractSimplicialComplex.realization)
    {X : Set (Fin S.numVertices →₀ ℝ)}
    (hX : X = {y : Fin S.numVertices →₀ ℝ | ∃ p ∈ R, ⇑y = barycentricCoord S p}) :
    IsRegion hT R ↔ IsSubcomplexSpace K X ∧
      ∀ s ∈ (simplicesIn K X).faces, ∃ u ∈ (simplicesIn K X).faces, s ⊆ u ∧ u.card = 4 := by
  choose v hv using h
  let c (p : M) : Fin S.numVertices →₀ ℝ := Finsupp.equivFunOnFinite.symm (barycentricCoord S p)
  have hc (p : M) : ⇑(c p) = barycentricCoord S p := Finsupp.coe_equivFunOnFinite_symm _
  have hcX {y : Fin S.numVertices →₀ ℝ} {p : M} (hy : ⇑y = barycentricCoord S p) :
      y ∈ X ↔ p ∈ R := by
    rw [hX]
    exact ⟨fun ⟨q, hq, hyq⟩ => coord_injective S (hy.symm.trans hyq) ▸ hq, fun hp => ⟨p, hp, hy⟩⟩
  have hcard (t : T.Tet) :
      ((univ.image (v t)).image fun i => Finsupp.single i (1 : ℝ)).card = 4 := by
    rw [Finset.card_image_of_injective _ Geometry.SimplicialComplex.single_one_injective,
      Finset.card_image_of_injective _ (corner_injective hv t), Finset.card_univ, Fintype.card_fin]
  constructor
  · intro hR
    have htet {t : T.Tet} (ht : t ∈ cellsIn hT R) :
        (univ.image (v t)).image (fun i => Finsupp.single i (1 : ℝ)) ∈ (simplicesIn K X).faces := by
      refine ⟨hK ▸ ⟨_, image_mem_faces hv t, rfl⟩, fun y hy => ?_⟩
      obtain ⟨p, hp⟩ := exists_coord_eq (image_mem_faces hv t) hy
      obtain ⟨x, rfl⟩ := (mem_range_tetMap hv).2 ((mem_hull hp).1 hy)
      exact (hcX hp).2 (hR.tetMap_mem ht x)
    refine ⟨⟨simplicesIn K X, fun s hs => hs.1,
      Set.Subset.antisymm (fun y hy => ?_) fun y hy => ?_⟩, fun s hs => ?_⟩
    · obtain ⟨s, hs, hys⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
      exact hs.2 hys
    · obtain ⟨p, hp, hyp⟩ := hX ▸ hy
      obtain ⟨t, ht, hpt⟩ := hR.exists_tetMap_eq hp
      exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨_, htet ht, (mem_hull hyp).2
        ((mem_range_tetMap hv).1 hpt)⟩
    · obtain ⟨u, hu, rfl⟩ := hK ▸ hs.1
      obtain ⟨q, hq, hqt⟩ := exists_subset hv hu
      have hqR : q ∈ R := (hcX (hc q)).1 (hs.2 ((mem_hull (hc q)).2 fun i hi =>
        by_contra fun h => hi ((hq i).1 h)))
      obtain ⟨t, ht, hpt⟩ := hR.exists_tetMap_eq hqR
      exact ⟨_, htet ht, Finset.image_subset_image (hqt t hpt), hcard t⟩
  · rintro ⟨⟨L, hL, hLX⟩, hpure⟩
    refine Set.Subset.antisymm (Set.iUnion₂_subset ?_) fun p hp => ?_
    · rintro t ht _ ⟨x, rfl⟩
      obtain ⟨s, hs, hy⟩ := Geometry.SimplicialComplex.mem_space_iff.1
        (hLX.symm ▸ (hcX (hc _)).2 ht : c (tetMap hT t stdSimplex.barycenter) ∈ L.space)
      obtain ⟨u, -, rfl⟩ := hK ▸ hL hs
      rw [← hcX (hc _), ← hLX]
      refine Geometry.SimplicialComplex.mem_space_iff.2 ⟨_, hs, (mem_hull (hc _)).2 fun i hi =>
        (mem_range_tetMap hv).1 ⟨x, rfl⟩ i fun hit => ?_⟩
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hit
      exact barycentre_ne_zero hv t a ((mem_hull (hc _)).1 hy _ hi)
    · obtain ⟨s, hs, hy⟩ := Geometry.SimplicialComplex.mem_space_iff.1
        (hLX.symm ▸ (hcX (hc _)).2 hp : c p ∈ L.space)
      obtain ⟨s', hs', hss, h4⟩ := hpure s ⟨hL hs, hLX ▸ L.convexHull_subset_space hs⟩
      obtain ⟨u, hu, rfl⟩ := hK ▸ hs'.1
      obtain ⟨q, -, hq⟩ := exists_subset hv hu
      obtain ⟨t, hqt⟩ := exists_tetMap_eq hT q
      have hut : u = univ.image (v t) := by
        refine Finset.eq_of_subset_of_card_le (hq t hqt) ?_
        rw [← Finset.card_image_of_injective u Geometry.SimplicialComplex.single_one_injective, h4,
          Finset.card_image_of_injective _ (corner_injective hv t), Finset.card_univ,
          Fintype.card_fin]
      have hmem : ∀ r ∈ Set.range (tetMap hT t), r ∈ R := fun r hr =>
        (hcX (hc r)).1 (hs'.2 ((mem_hull (hc _)).2 (hut ▸ (mem_range_tetMap hv).1 hr)))
      refine Set.mem_biUnion (show t ∈ cellsIn hT R from hmem _ ⟨_, rfl⟩) ?_
      exact (mem_range_tetMap hv).2 (hut ▸ (mem_hull (hc p)).1
        (convexHull_mono (Finset.coe_subset.2 hss) hy))

end Published2.Links.SpineCalculus
