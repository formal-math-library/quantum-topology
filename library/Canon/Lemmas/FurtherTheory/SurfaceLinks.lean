/-
The triangles at an edge and at a vertex of a triangulated surface.
-/
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Lemmas.SimplicialComplex.TriangleBoundaryCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The triangles at an edge and at a vertex of a triangulated surface

In a combinatorial surface with boundary the link of a vertex `v` is a finite complex whose
polyhedron is homeomorphic to the boundary of a triangle or to a segment.  So it is connected, and
each of its points has a neighbourhood with an injective continuous real function.  At a common end
`w` of three of its edges such a function would take a value twice, and a connected finite graph
with one or two edges at each vertex is a path or a cycle.

## Main results

* `FurtherTheory.SurfaceLinks.ncard_triangles`: an edge lies in one triangle or in two.
* `FurtherTheory.SurfaceLinks.ncard_boundary_edges`: at a vertex none or two of the edges lie in one
  triangle only.
* `FurtherTheory.SurfaceLinks.reflTransGen_triangles`: any two triangles at a vertex `v` are joined
  by a chain of triangles at `v` in which consecutive ones have a second vertex in common.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.SurfaceLinks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Real functions on a curve -/

/-- Of three connected sets of real numbers that miss `c` and have it in their closures, two have a
common point: two of them lie on one side of `c`. -/
theorem exists_inter_nonempty {c : ℝ} {S : Fin 3 → Set ℝ} (hS : ∀ i, IsPreconnected (S i))
    (hc : ∀ i, c ∉ S i) (hcl : ∀ i, c ∈ closure (S i)) :
    ∃ i j, i ≠ j ∧ (S i ∩ S j).Nonempty := by
  classical
  have hside : ∀ i, (∀ x ∈ S i, c < x) ∨ ∀ x ∈ S i, x < c := by
    intro i
    by_contra! h
    obtain ⟨⟨x, hx, hxc⟩, y, hy, hyc⟩ := h
    exact hc i ((hS i).ordConnected.out hx hy ⟨hxc, hyc⟩)
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => decide (∀ x ∈ S i, c < x)) (by simp)
  rw [decide_eq_decide] at h
  refine ⟨i, j, hij, ?_⟩
  by_cases hi : ∀ x ∈ S i, c < x
  · have hj := h.1 hi
    obtain ⟨a, ha⟩ := closure_nonempty_iff.1 ⟨c, hcl i⟩
    obtain ⟨b, hb, hba⟩ := mem_closure_iff.1 (hcl j) (Iio a) isOpen_Iio (hi a ha)
    obtain ⟨d, hd, hdb⟩ := mem_closure_iff.1 (hcl i) (Iio b) isOpen_Iio (hj b hba)
    exact ⟨b, (hS i).ordConnected.out hdb ha ⟨le_of_lt hd, le_of_lt hb⟩, hba⟩
  · have hi' := (hside i).resolve_left hi
    have hj' := (hside j).resolve_left fun hj => hi (h.2 hj)
    obtain ⟨a, ha⟩ := closure_nonempty_iff.1 ⟨c, hcl i⟩
    obtain ⟨b, hb, hba⟩ := mem_closure_iff.1 (hcl j) (Ioi a) isOpen_Ioi (hi' a ha)
    obtain ⟨d, hd, hdb⟩ := mem_closure_iff.1 (hcl i) (Ioi b) isOpen_Ioi (hj' b hba)
    exact ⟨b, (hS i).ordConnected.out ha hdb ⟨le_of_lt hb, le_of_lt hd⟩, hba⟩

/-- If a vertex `w` of a complex has a neighbourhood in the polyhedron with an injective continuous
real function, then it is not the common end of three edges. -/
theorem false_of_three_edges [DecidableEq E] {L : SimplicialComplex ℝ E} {w : E} {x : Fin 3 → E}
    (hx : Function.Injective x) (hxw : ∀ i, x i ≠ w) (hL : ∀ i, {w, x i} ∈ L.faces) {g : E → ℝ}
    (hg : ContinuousOn g L.space) {O : Set E} (hO : O ∈ 𝓝[L.space] w) (hinj : InjOn g O) :
    False := by
  have hseg : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap w (x i) t ∈ convexHull ℝ ((({w, x i} : Finset E)) : Set E) := by
    intro i t ht
    rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap]
    exact mem_image_of_mem _ ht
  have hspace : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap w (x i) t ∈ L.space := fun i t ht =>
    mem_space_iff.2 ⟨_, hL i, hseg i t ht⟩
  have hw : w ∈ L.space := by simpa using hspace 0 0 (by simp)
  have hwO : w ∈ O := mem_of_mem_nhdsWithin hw hO
  have hcont : ∀ i, Continuous (AffineMap.lineMap w (x i) : ℝ → E) := fun i =>
    AffineMap.lineMap_continuous
  have hlim : ∀ i, Tendsto (AffineMap.lineMap w (x i) : ℝ → E) (𝓝[>] 0) (𝓝[L.space] w) := by
    intro i
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((hcont i).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      exact hspace i t ⟨ht.1.le, ht.2.le⟩
  have hsmall : ∀ i, ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ ∀ t ∈ Ioo 0 u, AffineMap.lineMap w (x i) t ∈ O := by
    intro i
    obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hlim i).eventually hO)
    exact ⟨min u 1, lt_min hu one_pos, min_le_right _ _, fun t ht =>
      h ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩
  choose u hu0 hu1 huO using hsmall
  have hne : ∀ i, ∀ t : ℝ, 0 < t → AffineMap.lineMap w (x i) t ≠ w := by
    intro i t ht h
    rcases (AffineMap.lineMap_eq_left_iff (k := ℝ)).1 h with h | h
    · exact hxw i h.symm
    · exact ht.ne' h
  have hpre : ∀ i, IsPreconnected (g '' (AffineMap.lineMap w (x i) '' Ioo (0 : ℝ) (u i))) := by
    intro i
    refine (isPreconnected_Ioo.image _ (hcont i).continuousOn).image g (hg.mono ?_)
    rintro _ ⟨t, ht, rfl⟩
    exact hspace i t ⟨ht.1.le, ht.2.le.trans (hu1 i)⟩
  have hmiss : ∀ i, g w ∉ g '' (AffineMap.lineMap w (x i) '' Ioo (0 : ℝ) (u i)) := by
    rintro i ⟨_, ⟨t, ht, rfl⟩, h⟩
    exact hne i t ht.1 (hinj (huO i t ht) hwO h)
  have hclos : ∀ i, g w ∈ closure (g '' (AffineMap.lineMap w (x i) '' Ioo (0 : ℝ) (u i))) := by
    intro i
    refine mem_closure_of_tendsto ((hg w hw).tendsto.comp (hlim i)) ?_
    filter_upwards [Ioo_mem_nhdsGT (hu0 i)] with t ht
    exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  obtain ⟨i, j, hij, y, hyi, hyj⟩ := exists_inter_nonempty hpre hmiss hclos
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hyi
  obtain ⟨_, ⟨s, hs, rfl⟩, h⟩ := hyj
  have heq := hinj (huO j s hs) (huO i t ht) h
  have hmem := L.inter_subset_convexHull (hL i) (hL j)
    ⟨hseg i t ⟨ht.1.le, ht.2.le.trans (hu1 i)⟩,
      heq ▸ hseg j s ⟨hs.1.le, hs.2.le.trans (hu1 j)⟩⟩
  have hcap : (({w, x i} : Finset E) : Set E) ∩ (({w, x j} : Finset E) : Set E) = {w} := by
    ext z
    simp only [Finset.coe_pair, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h₁ | h₁, h₂ | h₂⟩
      · exact h₁
      · exact h₁
      · exact h₂
      · exact absurd (hx (h₁.symm.trans h₂)) hij
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  rw [hcap, convexHull_singleton] at hmem
  exact hne i t ht.1 hmem

/-! ### The polyhedron of a link -/

/-- A piecewise linear homeomorphism onto a complex in `Fin n →₀ ℝ`, in coordinates: a continuous
injective map with the same image. -/
theorem exists_coordinates {n : ℕ} {L : SimplicialComplex ℝ E}
    {S : SimplicialComplex ℝ (Fin n →₀ ℝ)} (e : PLEquiv L S) :
    ∃ f : E → Fin n → ℝ, ContinuousOn f L.space ∧ InjOn f L.space ∧
      f '' L.space = (fun (y : Fin n →₀ ℝ) i => y i) '' S.space := by
  classical
  let f : E → Fin n → ℝ := fun x =>
    if hx : x ∈ L.space then fun i => (e.toFun ⟨x, hx⟩ : Fin n →₀ ℝ) i else 0
  have hf : ∀ x : L.space, f x = fun i => (e.toFun x : Fin n →₀ ℝ) i := fun x => dif_pos x.2
  obtain ⟨-, T, hT, hTL, hg⟩ := e.isPLMap_toFun
  refine ⟨f, continuousOn_iff_continuous_domRestrict.2
    (continuous_of_forall_faces_exists_affineMap T hT hTL _ fun s hs => ?_),
    fun x hx y hy h => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := hg s hs
    exact ⟨(Finsupp.lcoeFun (R := ℝ)).toAffineMap.comp g, fun x hx =>
      (hf x).trans (congrArg (fun (y : Fin n →₀ ℝ) i => y i) (hg x hx))⟩
  · rw [hf ⟨x, hx⟩, hf ⟨y, hy⟩] at h
    exact congrArg Subtype.val (e.toEquiv.injective (Subtype.ext (DFunLike.ext _ _ (congrFun h))))
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (e.toFun ⟨x, hx⟩).2, (hf ⟨x, hx⟩).symm⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e.invFun ⟨z, hz⟩, (e.invFun ⟨z, hz⟩).2, ?_⟩
      rw [hf, e.right_inv]

/-- The polyhedron of a finite complex with a continuous injective map onto a connected set is
connected. -/
theorem isPreconnected_space {n : ℕ} {L : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    {f : E → Fin n → ℝ} (hf : ContinuousOn f L.space) (hinj : InjOn f L.space)
    (hS : IsPreconnected (f '' L.space)) : IsPreconnected L.space := by
  have hcpt : IsCompact L.space :=
    hL.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have := isCompact_iff_compactSpace.1 hcpt
  have hemb : IsEmbedding (L.space.domRestrict f) :=
    (hf.domRestrict.isClosedEmbedding hinj.injective).isEmbedding
  rw [← range_domRestrict, ← image_univ, hemb.isInducing.isPreconnected_image] at hS
  exact isPreconnected_iff_preconnectedSpace.2 ⟨hS⟩

/-- The link of a vertex of a surface with boundary: its polyhedron is connected and has more than
one point, and every point of it has a neighbourhood with an injective continuous real function. -/
theorem space_link [DecidableEq E] {K : SimplicialComplex ℝ E}
    (hK : K.IsCombinatorialManifoldWithBoundary 2) {v : E} (hv : {v} ∈ K.faces) :
    IsPreconnected (K.link {v}).space ∧ (K.link {v}).space.Nontrivial ∧
      ∀ w ∈ (K.link {v}).space, ∃ g : E → ℝ, ContinuousOn g (K.link {v}).space ∧
        ∃ O ∈ 𝓝[(K.link {v}).space] w, InjOn g O := by
  have hfin : (K.link {v}).faces.Finite := hK.1.subset fun _ h => h.1
  rcases hK.2 v (mem_vertices.2 hv) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · obtain ⟨f, hfc, hfi, hfr⟩ := exists_coordinates e
    have himage : (fun (y : Fin (2 + 1) →₀ ℝ) i => y i) '' (stdSimplexBoundary 2).space =
        triangleBoundaryCoords := by
      rw [← range_coe_space_stdSimplexBoundary_two, image_eq_range]
    rw [himage] at hfr
    have hmem : ∀ x ∈ (K.link {v}).space, (∀ i, 0 ≤ f x i) ∧ f x 0 + f x 1 + f x 2 = 1 ∧
        ∃ k, f x k = 0 := fun x hx => hfr.subset ⟨x, hx, rfl⟩
    refine ⟨isPreconnected_space hfin hfc hfi ?_, ?_, fun w hw => ?_⟩
    · exact hfr ▸ isPreconnected_iff_preconnectedSpace.2
        (TriangleBoundary.homeomorphCircle.symm.surjective.denseRange.preconnectedSpace
          TriangleBoundary.homeomorphCircle.symm.continuous)
    · obtain ⟨x, hx, hfx⟩ := hfr.superset (show ![1, 0, 0] ∈ triangleBoundaryCoords from
        ⟨fun i => by fin_cases i <;> simp, by simp, 1, by simp⟩)
      obtain ⟨y, hy, hfy⟩ := hfr.superset (show ![0, 1, 0] ∈ triangleBoundaryCoords from
        ⟨fun i => by fin_cases i <;> simp, by simp, 0, by simp⟩)
      refine ⟨x, hx, y, hy, fun h => ?_⟩
      have h0 := congrFun (hfx.symm.trans ((congrArg f h).trans hfy)) 0
      simp at h0
    · obtain ⟨hw0, hw1, -⟩ := hmem w hw
      obtain ⟨i, hi⟩ : ∃ i, 0 < f w i := by
        by_contra! h
        linarith [h 0, h 1, h 2]
      have hc : ∀ j, ContinuousOn (fun x => f x j) (K.link {v}).space := fun j =>
        (continuous_apply j).comp_continuousOn hfc
      refine ⟨fun x => f x (i + 1) - f x (i + 2), (hc _).sub (hc _),
        {x | x ∈ (K.link {v}).space ∧ 0 < f x i},
        inter_mem self_mem_nhdsWithin ((hc i w hw).eventually (lt_mem_nhds hi)), ?_⟩
      rintro x ⟨hx, hxi⟩ y ⟨hy, hyi⟩ hxy
      obtain ⟨hx0, hx1, k, hk⟩ := hmem x hx
      obtain ⟨hy0, hy1, l, hl⟩ := hmem y hy
      have hx01 := hx0 0
      have hx02 := hx0 1
      have hx03 := hx0 2
      have hy01 := hy0 0
      have hy02 := hy0 1
      have hy03 := hy0 2
      refine hfi hx hy (funext fun m => ?_)
      fin_cases i <;> fin_cases k <;> fin_cases l <;> fin_cases m <;>
        simp at hxi hyi hxy hk hl hx01 hx02 hx03 hy01 hy02 hy03 ⊢ <;> linarith
  · obtain ⟨f, hfc, hfi, hfr⟩ := exists_coordinates e
    have himage : (fun (y : Fin (1 + 1) →₀ ℝ) i => y i) '' (stdSimplex 1).space =
        _root_.stdSimplex ℝ (Fin (1 + 1)) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact sum_eq_one_of_mem_space_onFinsupp hx
      · rintro ⟨h0, h1⟩
        exact ⟨Finsupp.equivFunOnFinite.symm z, (mem_space_onFinsupp _ _).2
          ⟨Finset.univ, Finset.univ_nonempty, h0, h1, fun i hi => absurd (Finset.mem_univ i) hi⟩,
          rfl⟩
    rw [himage] at hfr
    have hmem : ∀ x ∈ (K.link {v}).space, f x 0 + f x 1 = 1 := fun x hx => by
      have h := (hfr.subset ⟨x, hx, rfl⟩).2
      rwa [Fin.sum_univ_two] at h
    refine ⟨isPreconnected_space hfin hfc hfi (hfr ▸ (convex_stdSimplex ℝ _).isPreconnected), ?_,
      fun w _ => ⟨fun x => f x 0, (continuous_apply 0).comp_continuousOn hfc, _,
        self_mem_nhdsWithin, fun x hx y hy h => hfi hx hy (funext fun m => ?_)⟩⟩
    · obtain ⟨x, hx, hfx⟩ := hfr.superset (single_mem_stdSimplex ℝ (0 : Fin (1 + 1)))
      obtain ⟨y, hy, hfy⟩ := hfr.superset (single_mem_stdSimplex ℝ (1 : Fin (1 + 1)))
      refine ⟨x, hx, y, hy, fun h => ?_⟩
      have h0 := congrFun (hfx.symm.trans ((congrArg f h).trans hfy)) 0
      simp at h0
    · have hx1 := hmem x hx
      have hy1 := hmem y hy
      simp only at h
      fin_cases m <;> simp <;> linarith

/-! ### The graph of a link -/

variable [DecidableEq E]

/-- The graph of the vertices and edges of a complex. -/
def edgeGraph (L : SimplicialComplex ℝ E) : SimpleGraph {w : E // {w} ∈ L.faces} where
  Adj a b := a ≠ b ∧ {a.1, b.1} ∈ L.faces
  symm := ⟨fun a b h => ⟨h.1.symm, Finset.pair_comm a.1 b.1 ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- If the polyhedron of a finite complex is connected, so is its graph. -/
theorem preconnected_edgeGraph {L : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    (hc : IsPreconnected L.space) : (edgeGraph L).Preconnected := by
  intro a b
  by_contra hab
  -- the faces with a vertex that is joined to `a`, and those with a vertex that is not
  let F : Set (Finset E) := {s | s ∈ L.faces ∧ ∃ z : {w : E // {w} ∈ L.faces},
    z.1 ∈ s ∧ (edgeGraph L).Reachable a z}
  let G : Set (Finset E) := {s | s ∈ L.faces ∧ ∃ z : {w : E // {w} ∈ L.faces},
    z.1 ∈ s ∧ ¬ (edgeGraph L).Reachable a z}
  have hclosed : ∀ P ⊆ L.faces, IsClosed (⋃ s ∈ P, convexHull ℝ (s : Set E)) := fun P hP =>
    (hL.subset hP).isClosed_biUnion fun s _ =>
      (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hvert : ∀ s ∈ L.faces, ∀ z ∈ s, {z} ∈ L.faces := fun s hs z hz =>
    L.down_closed hs (Finset.singleton_subset_iff.2 hz) (Finset.singleton_nonempty z)
  have hsame : ∀ s ∈ L.faces, ∀ y z : {w : E // {w} ∈ L.faces}, y.1 ∈ s → z.1 ∈ s →
      (edgeGraph L).Reachable a y → (edgeGraph L).Reachable a z := by
    intro s hs y z hy hz h
    by_cases hyz : y = z
    · exact hyz ▸ h
    · exact h.trans (SimpleGraph.Adj.reachable ⟨hyz, L.down_closed hs
        (by simp [Finset.insert_subset_iff, hy, hz]) (Finset.insert_nonempty _ _)⟩)
  have hcover : L.space ⊆
      (⋃ s ∈ F, convexHull ℝ (s : Set E)) ∪ ⋃ s ∈ G, convexHull ℝ (s : Set E) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
    obtain ⟨y, hy⟩ := L.nonempty_of_mem_faces hs
    by_cases h : (edgeGraph L).Reachable a ⟨y, hvert s hs y hy⟩
    · exact Or.inl (mem_biUnion (show s ∈ F from ⟨hs, _, hy, h⟩) hxs)
    · exact Or.inr (mem_biUnion (show s ∈ G from ⟨hs, _, hy, h⟩) hxs)
  obtain ⟨x, -, hxF, hxG⟩ := isPreconnected_closed_iff.1 hc _ _ (hclosed F fun _ h => h.1)
    (hclosed G fun _ h => h.1) hcover
    ⟨a, mem_space_iff.2 ⟨_, a.2, subset_convexHull ℝ _ (by simp)⟩,
      mem_biUnion (show {a.1} ∈ F from ⟨a.2, a, by simp, .refl _⟩)
        (subset_convexHull ℝ _ (by simp))⟩
    ⟨b, mem_space_iff.2 ⟨_, b.2, subset_convexHull ℝ _ (by simp)⟩,
      mem_biUnion (show {b.1} ∈ G from ⟨b.2, b, by simp, hab⟩)
        (subset_convexHull ℝ _ (by simp))⟩
  obtain ⟨s, ⟨hs, y, hys, hy⟩, hxs⟩ := mem_iUnion₂.1 hxF
  obtain ⟨t, ⟨ht, z, hzt, hz⟩, hxt⟩ := mem_iUnion₂.1 hxG
  obtain ⟨q, hqs, hqt⟩ := convexHull_nonempty_iff.1 ⟨x, L.inter_subset_convexHull hs ht ⟨hxs, hxt⟩⟩
  exact hz (hsame t ht ⟨q, hvert s hs q hqs⟩ z hqt hzt (hsame s hs y _ hys hqs hy))

/-- A finite connected graph with one or two edges at each vertex has none or two vertices with one
edge: it is a cycle or a path. -/
theorem card_degree_eq_one {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hdeg : ∀ v, G.degree v = 1 ∨ G.degree v = 2) :
    (Finset.univ.filter fun v => G.degree v = 1).card = 0 ∨
      (Finset.univ.filter fun v => G.degree v = 1).card = 2 := by
  classical
  have h1 := hG.card_vert_le_card_edgeSet_add_one
  have h2 := G.sum_degrees_eq_twice_card_edges
  have h3 : ∑ v, G.degree v + (Finset.univ.filter fun v => G.degree v = 1).card =
      2 * Fintype.card V := by
    have h (v : V) : G.degree v + (if G.degree v = 1 then 1 else 0) = 2 := by
      rcases hdeg v with h | h <;> simp [h]
    rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun v _ => h v]
    simp [mul_comm]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h1
  omega

/-! ### Triangles at an edge and at a vertex -/

variable {K : SimplicialComplex ℝ E} {v w : E}

/-- The vertices of the link of `v` are the other ends of the edges at `v`. -/
theorem singleton_mem_link : {w} ∈ (K.link {v}).faces ↔ v ≠ w ∧ {v, w} ∈ K.faces := by
  constructor
  · rintro ⟨-, h, h'⟩
    exact ⟨Finset.disjoint_singleton.1 h, by rwa [Finset.insert_eq]⟩
  · rintro ⟨h, h'⟩
    exact ⟨K.down_closed h' (by simp) (Finset.singleton_nonempty w), Finset.disjoint_singleton.2 h,
      by rwa [← Finset.insert_eq]⟩

/-- The edges of the link of `v` are the opposite sides of the triangles at `v`. -/
theorem adj_edgeGraph_link {a b : {w : E // {w} ∈ (K.link {v}).faces}} :
    (edgeGraph (K.link {v})).Adj a b ↔ a ≠ b ∧ {v, a.1, b.1} ∈ K.faces := by
  refine and_congr_right fun hab => ⟨fun h => by rw [Finset.insert_eq]; exact h.2.2, fun h =>
    ⟨K.down_closed h (by simp) (Finset.insert_nonempty _ _), ?_, by rwa [← Finset.insert_eq]⟩⟩
  simp [(singleton_mem_link.1 a.2).1, (singleton_mem_link.1 b.2).1]

/-- The triangles at the edge `{v, w}` are the edges at `w` in the link of `v`. -/
theorem triangles_eq_image (w : {w : E // {w} ∈ (K.link {v}).faces}) :
    {t | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w.1 ∈ t} =
      (fun b : {w : E // {w} ∈ (K.link {v}).faces} => ({v, w.1, b.1} : Finset E)) ''
        (edgeGraph (K.link {v})).neighborSet w := by
  obtain ⟨hvw, -⟩ := singleton_mem_link.1 w.2
  ext t
  constructor
  · rintro ⟨ht, hc, hvt, hwt⟩
    have hwt' := Finset.mem_erase.2 ⟨hvw.symm, hwt⟩
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (show ((t.erase v).erase w.1).card = 1 by
      rw [Finset.card_erase_of_mem hwt', Finset.card_erase_of_mem hvt, hc])
    have hbt : b ∈ (t.erase v).erase w.1 := hb ▸ Finset.mem_singleton_self b
    obtain ⟨hbw, hbv, hbt⟩ : b ≠ w.1 ∧ b ≠ v ∧ b ∈ t := by simpa using hbt
    have hte : t = {v, w.1, b} := by
      rw [← Finset.insert_erase hvt, ← Finset.insert_erase hwt', hb]
    have hbL : {b} ∈ (K.link {v}).faces := singleton_mem_link.2 ⟨hbv.symm, K.down_closed ht
      (by simp [Finset.insert_subset_iff, hvt, hbt]) (Finset.insert_nonempty _ _)⟩
    exact ⟨⟨b, hbL⟩, adj_edgeGraph_link.2 ⟨fun h => hbw (congrArg Subtype.val h).symm, hte ▸ ht⟩,
      hte.symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨hwb, hb⟩ := adj_edgeGraph_link.1 hb
    exact ⟨hb, Finset.card_eq_three.2 ⟨v, w.1, b.1, hvw, (singleton_mem_link.1 b.2).1,
      fun h => hwb (Subtype.ext h), rfl⟩, by simp, by simp⟩

/-- The number of triangles at the edge `{v, w}` is the number of edges at `w` in the link of
`v`. -/
theorem ncard_triangles_eq_degree [Fintype {w : E // {w} ∈ (K.link {v}).faces}]
    [DecidableRel (edgeGraph (K.link {v})).Adj] (w : {w : E // {w} ∈ (K.link {v}).faces}) :
    {t | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w.1 ∈ t}.ncard = (edgeGraph (K.link {v})).degree w := by
  rw [triangles_eq_image, InjOn.ncard_image, ← SimpleGraph.card_neighborSet_eq_degree,
    Set.ncard_eq_toFinset_card', Set.toFinset_card]
  intro a ha b _ hab
  obtain ⟨hwa, -⟩ := adj_edgeGraph_link.1 ha
  have h : a.1 ∈ ({v, w.1, b.1} : Finset E) :=
    (show ({v, w.1, a.1} : Finset E) = {v, w.1, b.1} from hab) ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h
  · exact absurd h.symm (singleton_mem_link.1 a.2).1
  · exact absurd (Subtype.ext h.symm) hwa
  · exact Subtype.ext h

variable (hK : K.IsCombinatorialManifoldWithBoundary 2)
include hK

/-- In the link of a vertex of a surface with boundary every vertex has one or two edges. -/
theorem degree_edgeGraph_link (hv : {v} ∈ K.faces) [Fintype {w : E // {w} ∈ (K.link {v}).faces}]
    [DecidableRel (edgeGraph (K.link {v})).Adj] (w : {w : E // {w} ∈ (K.link {v}).faces}) :
    (edgeGraph (K.link {v})).degree w = 1 ∨ (edgeGraph (K.link {v})).degree w = 2 := by
  have hfin : (K.link {v}).faces.Finite := hK.1.subset fun _ h => h.1
  obtain ⟨hc, ⟨x, hx, y, hy, hxy⟩, hchart⟩ := space_link hK hv
  have hG := preconnected_edgeGraph hfin hc
  have : Nontrivial {w : E // {w} ∈ (K.link {v}).faces} := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have key : ∀ z ∈ (K.link {v}).space, z = w.1 := fun z hz => by
      obtain ⟨s, hs, hzs⟩ := mem_space_iff.1 hz
      have hsub : (s : Set E) ⊆ {w.1} := fun a ha => congrArg Subtype.val (h.elim
        ⟨a, (K.link {v}).down_closed hs (Finset.singleton_subset_iff.2 ha)
          (Finset.singleton_nonempty a)⟩ w)
      simpa using convexHull_mono hsub hzs
    exact hxy ((key x hx).trans (key y hy).symm)
  have hpos := hG.degree_pos_of_nontrivial w
  by_contra! h
  have hlt : 2 < ((edgeGraph (K.link {v})).neighborFinset w).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hlt
  rw [SimpleGraph.mem_neighborFinset] at ha hb hc
  obtain ⟨g, hg, O, hO, hinj⟩ := hchart w.1
    (mem_space_iff.2 ⟨_, w.2, subset_convexHull ℝ _ (by simp)⟩)
  refine false_of_three_edges (x := fun i => (![a, b, c] i).1) (fun i j hij => ?_) (fun i => ?_)
    (fun i => ?_) hg hO hinj
  · have hij := Subtype.ext hij
    fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    · exact fun h => ha.1 (Subtype.ext h.symm)
    · exact fun h => hb.1 (Subtype.ext h.symm)
    · exact fun h => hc.1 (Subtype.ext h.symm)
  · fin_cases i
    · exact ha.2
    · exact hb.2
    · exact hc.2

/-- **An edge of a surface with boundary lies in one triangle or in two.** -/
theorem ncard_triangles (hvw : v ≠ w) (he : {v, w} ∈ K.faces) :
    {t | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard = 1 ∨
      {t | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard = 2 := by
  classical
  have hfin : (K.link {v}).faces.Finite := hK.1.subset fun _ h => h.1
  have : Finite {w : E // {w} ∈ (K.link {v}).faces} :=
    Set.finite_coe_iff.2 (hfin.preimage Finset.singleton_injective.injOn)
  have := Fintype.ofFinite {w : E // {w} ∈ (K.link {v}).faces}
  have h := ncard_triangles_eq_degree (K := K) (v := v) ⟨w, singleton_mem_link.2 ⟨hvw, he⟩⟩
  have hv : {v} ∈ K.faces := K.down_closed he (by simp) (Finset.singleton_nonempty v)
  rw [h]
  exact degree_edgeGraph_link hK hv _

/-- **At a vertex of a surface with boundary none or two of the edges are boundary edges**, edges
in one triangle only. -/
theorem ncard_boundary_edges (v : E) :
    {w | v ≠ w ∧ {v, w} ∈ K.faces ∧
        {t | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard = 1}.ncard = 0 ∨
      {w | v ≠ w ∧ {v, w} ∈ K.faces ∧
        {t | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard = 1}.ncard = 2 := by
  classical
  by_cases hv : {v} ∈ K.faces
  swap
  · refine Or.inl ?_
    rw [eq_empty_of_forall_notMem (s := {w | v ≠ w ∧ {v, w} ∈ K.faces ∧ _}) fun w hw =>
      hv (K.down_closed hw.2.1 (by simp) (Finset.singleton_nonempty v)), ncard_empty]
  have hfin : (K.link {v}).faces.Finite := hK.1.subset fun _ h => h.1
  have : Finite {w : E // {w} ∈ (K.link {v}).faces} :=
    Set.finite_coe_iff.2 (hfin.preimage Finset.singleton_injective.injOn)
  have := Fintype.ofFinite {w : E // {w} ∈ (K.link {v}).faces}
  obtain ⟨hc, ⟨x, hx, -⟩, -⟩ := space_link hK hv
  have hne : Nonempty {w : E // {w} ∈ (K.link {v}).faces} := by
    obtain ⟨s, hs, -⟩ := mem_space_iff.1 hx
    obtain ⟨a, ha⟩ := (K.link {v}).nonempty_of_mem_faces hs
    exact ⟨a, (K.link {v}).down_closed hs (Finset.singleton_subset_iff.2 ha)
      (Finset.singleton_nonempty a)⟩
  have h := card_degree_eq_one (G := edgeGraph (K.link {v})) ⟨preconnected_edgeGraph hfin hc⟩
    (degree_edgeGraph_link hK hv)
  have hset : {w | v ≠ w ∧ {v, w} ∈ K.faces ∧
      {t | t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard = 1} = Subtype.val ''
        (SetLike.coe (Finset.univ.filter fun w : {w : E // {w} ∈ (K.link {v}).faces} =>
          (edgeGraph (K.link {v})).degree w = 1)) := by
    ext w
    constructor
    · rintro ⟨hvw, he, h1⟩
      exact ⟨⟨w, singleton_mem_link.2 ⟨hvw, he⟩⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (ncard_triangles_eq_degree _).symm.trans h1⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hvw, he⟩ := singleton_mem_link.1 w.2
      exact ⟨hvw, he, (ncard_triangles_eq_degree w).trans (Finset.mem_filter.1 hw).2⟩
  rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
  exact h

/-- **The triangles at a vertex `v` of a surface with boundary form one chain**: from any of them
one comes to any other by steps between triangles at `v` that have a second vertex in common. -/
theorem reflTransGen_triangles {s t : Finset E} (hs : s ∈ K.faces ∧ s.card = 3 ∧ v ∈ s)
    (ht : t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t) :
    Relation.ReflTransGen (fun s t : Finset E => (s ∈ K.faces ∧ s.card = 3 ∧ v ∈ s) ∧
      (t ∈ K.faces ∧ t.card = 3 ∧ v ∈ t) ∧ ∃ w, v ≠ w ∧ w ∈ s ∧ w ∈ t) s t := by
  have hother : ∀ s : Finset E, s ∈ K.faces ∧ s.card = 3 ∧ v ∈ s →
      ∃ a : {w : E // {w} ∈ (K.link {v}).faces}, a.1 ∈ s := fun s hs => by
    obtain ⟨a, ha, hav⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) v
    exact ⟨⟨a, singleton_mem_link.2 ⟨hav.symm, K.down_closed hs.1
      (by simp [Finset.insert_subset_iff, hs.2.2, ha]) (Finset.insert_nonempty _ _)⟩⟩, ha⟩
  obtain ⟨a, ha⟩ := hother s hs
  obtain ⟨b, hb⟩ := hother t ht
  have hfin : (K.link {v}).faces.Finite := hK.1.subset fun _ h => h.1
  have hv : {v} ∈ K.faces :=
    K.down_closed hs.1 (by simpa using hs.2.2) (Finset.singleton_nonempty v)
  have hab := preconnected_edgeGraph hfin (space_link hK hv).1 a b
  rw [SimpleGraph.reachable_iff_reflTransGen] at hab
  induction hab generalizing t with
  | refl => exact .single ⟨hs, ht, a, (singleton_mem_link.1 a.2).1, ha, hb⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hne, hf⟩ := adj_edgeGraph_link.1 hbc
    have hu : {v, b.1, c.1} ∈ K.faces ∧ ({v, b.1, c.1} : Finset E).card = 3 ∧
        v ∈ ({v, b.1, c.1} : Finset E) :=
      ⟨hf, Finset.card_eq_three.2 ⟨v, b.1, c.1, (singleton_mem_link.1 b.2).1,
        (singleton_mem_link.1 c.2).1, fun h => hne (Subtype.ext h), rfl⟩, by simp⟩
    exact (ih hu (by simp)).tail ⟨hu, ht, c, (singleton_mem_link.1 c.2).1, by simp, hb⟩

end FurtherTheory.SurfaceLinks
