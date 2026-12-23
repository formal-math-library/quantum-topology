/-
Anchors of the vertices of a subdivision.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.ShortEdges
import Canon.Lemmas.DefectTQFT.PL.FullSubcomplexRefinement
import Canon.Lemmas.Links2.Proofs.BarycentricWeights.OpenStar
import Canon.Lemmas.PiecewiseLinear.StarFinite
import Canon.Published2.SimplicialApproximation
import Canon.Topology.PiecewiseLinear.LocallyFinite

/-!
# Anchors of the vertices of a subdivision

The proofs refine a surface made of triangles in space and give to every vertex `v` of the
refinement an anchor `ρ v`, a vertex of the old triangles in which the new triangles at `v` lie.
For a surface without boundary these are the official simplicial approximations of the identity.

At a vertex on the boundary the official notion asks for more.  It sends a new vertex in the middle
of a boundary edge to an end of this edge, and for the proofs the third corner of the triangle at
the edge will do as well.

## Main results

* `Published2.Links.SimplicialComplex.isSimplicialApproximation_id_iff`,
  `Published2.Links.SimplicialComplex.isAnchored_iff_forall_vertices`: both notions in terms of the
  simplices, or the triangles, on which a vertex lies.
* `Published2.Links.SimplicialComplex.isAnchored_iff`: they agree without boundary.
* `Published2.Links.SimplicialComplex.isAnchored_of_isSimplicialApproximation`: one implies the
  other in general.
-/

open Geometry Geometry.SimplicialComplex Published2.OpenStar Set Topology
open Canon.TriangleSurface (boundary mem_edges)
open LowDimensionalTopology.Tower (IsAnchored)

namespace Published2.Links.SimplicialComplex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K L : SimplicialComplex ℝ V}
  {ρ : V → V}

/-- A positive combination of the vertices of a simplex lies in the open stars of these vertices
alone. -/
theorem sum_mem_openStar_iff {s : Finset V} (hs : s ∈ K.faces) {c : V → ℝ} (hc : ∀ v ∈ s, 0 < c v)
    (h1 : ∑ v ∈ s, c v = 1) {w : V} : ∑ v ∈ s, c v • v ∈ openStar K {w} ↔ w ∈ s := by
  simp only [openStar, starFaces, mem_iUnion, Finset.singleton_subset_iff, exists_prop]
  constructor
  · rintro ⟨t, ⟨ht, hw⟩, hx⟩
    exact (BarycentricWeights.sum_mem_simplexInterior_iff hs ht hc h1).1 hx ▸ hw
  · exact fun hw =>
      ⟨s, ⟨hs, hw⟩, (BarycentricWeights.sum_mem_simplexInterior_iff hs hs hc h1).2 rfl⟩

/-- Every point of the polyhedron is a positive combination of the vertices of a simplex. -/
theorem exists_eq_sum {x : V} (hx : x ∈ K.space) : ∃ s ∈ K.faces, ∃ c : V → ℝ,
    (∀ v ∈ s, 0 < c v) ∧ ∑ v ∈ s, c v = 1 ∧ ∑ v ∈ s, c v • v = x := by
  obtain ⟨c, ⟨hc, h0, h1⟩, rfl⟩ := mem_space_iff_exists_weights.1 hx
  exact ⟨c.support, hc, c, fun v hv => (h0 v).lt_of_ne (Finsupp.mem_support_iff.1 hv).symm,
    by simpa [Finsupp.linearCombination_apply, Finsupp.sum] using h1, rfl⟩

/-- A vertex of a complex is a vertex of each simplex on which it lies. -/
theorem mem_of_mem_convexHull {v : V} (hv : v ∈ K.vertices) {t : Finset V} (ht : t ∈ K.faces)
    (h : v ∈ convexHull ℝ (t : Set V)) : v ∈ t :=
  subset_of_pos_weights hv ht (a := fun _ => 1) (by simp) (by simp) (by simpa using h)
    (Finset.mem_singleton_self v)

/-- A simplicial approximation of the identity from a subdivision sends every vertex to a vertex of
all simplices on which it lies. -/
theorem isSimplicialApproximation_id_iff (h : K.IsSubdivisionOf L) :
    IsSimplicialApproximation K L ρ id ↔
      ∀ v ∈ K.vertices, ∀ t ∈ L.faces, v ∈ convexHull ℝ (t : Set V) → ρ v ∈ t := by
  classical
  constructor
  · intro hρ v hv t ht hvt
    have hx : v ∈ openStar K {v} := by
      simpa using (sum_mem_openStar_iff (K := K) (s := {v}) hv (c := fun _ => 1) (by simp)
        (by simp) (w := v)).2 (by simp)
    obtain ⟨s, hs, c, hc, h1, hv'⟩ := exists_eq_sum (K := L) (h.1 ▸ K.vertices_subset_space hv)
    exact subset_of_pos_weights hs ht hc h1 (hv' ▸ hvt)
      ((sum_mem_openStar_iff hs hc h1).1 (by rw [hv']; exact hρ v hv hx))
  · intro hρ v hv x hx
    have hxK : x ∈ K.space := by
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
      exact K.convexHull_subset_space ht.1 hxt.1
    obtain ⟨s, hs, c, hc, h1, rfl⟩ := exists_eq_sum hxK
    obtain ⟨t, ht, d, hd, h2, hx'⟩ := exists_eq_sum (K := L) (h.1 ▸ hxK)
    obtain ⟨u, hu, hsu⟩ := h.2.1 s hs
    rw [sum_mem_openStar_iff hs hc h1] at hx
    rw [id, ← hx', sum_mem_openStar_iff ht hd h2]
    refine hρ v hv t ht (subset_convexHull_of_sum_mem ht hu hsu hc h1 (hx' ▸ ?_) hx)
    exact Finset.mem_convexHull'.2 ⟨d, fun v hv => (hd v hv).le, h2, rfl⟩

variable [DecidableEq V] {S T : Finset (Finset V)}

/-- Let the triangles `S` generate a subdivision of the complex that the triangles `T` generate. The
map `ρ` gives anchors to the vertices exactly when it sends every vertex to a corner of each
triangle in `T` on which it lies. -/
theorem isAnchored_iff_forall_vertices (h : K.IsSubdivisionOf L)
    (hS : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ t ∈ S, s ⊆ t)
    (hT : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ ∃ t ∈ T, s ⊆ t) (hS3 : ∀ s ∈ S, s.card = 3)
    (hT3 : ∀ t ∈ T, t.card = 3) :
    IsAnchored T S ρ ↔
      ∀ v ∈ K.vertices, ∀ t ∈ T, v ∈ convexHull ℝ (t : Set V) → ρ v ∈ t := by
  have hSK : ∀ s ∈ S, s ∈ K.faces := fun s hs =>
    (hS s).2 ⟨Finset.card_pos.1 (by rw [hS3 s hs]; norm_num), s, hs, subset_rfl⟩
  have hTL : ∀ t ∈ T, t ∈ L.faces := fun t ht =>
    (hT t).2 ⟨Finset.card_pos.1 (by rw [hT3 t ht]; norm_num), t, ht, subset_rfl⟩
  constructor
  · intro hρ v hv u hu hvu
    have hpos : (0 : ℝ) < (u.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (by rw [hT3 u hu]; norm_num))
    have hsum : ∑ _y ∈ u, (u.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (inv_pos.1 hpos).ne']
    obtain ⟨b, hb, hb1, hbv⟩ := Finset.mem_convexHull'.1 hvu
    set z := ∑ y ∈ u, (u.card : ℝ)⁻¹ • y with hz
    have hclosed : IsClosed (⋃ s ∈ S.filter (v ∉ ·), convexHull ℝ (s : Set V)) :=
      isClosed_biUnion_finset fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed
    have hv' : AffineMap.lineMap v z (0 : ℝ) ∈
        (⋃ s ∈ S.filter (v ∉ ·), convexHull ℝ (s : Set V))ᶜ := fun h' => by
      obtain ⟨s, hs, hvs⟩ := mem_iUnion₂.1 h'
      rw [AffineMap.lineMap_apply_zero] at hvs
      rw [Finset.mem_filter] at hs
      exact hs.2 (mem_of_mem_convexHull hv (hSK s hs.1) hvs)
    have hev := ((AffineMap.lineMap_continuous (R := ℝ) (p := v) (q := z)).continuousAt.eventually
      (hclosed.isOpen_compl.mem_nhds hv')).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨r, hr, hr0, hr1⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
    have hw : AffineMap.lineMap v z r = ∑ y ∈ u, ((1 - r) * b y + r * (u.card : ℝ)⁻¹) • y := by
      rw [AffineMap.lineMap_apply_module, ← hbv, hz, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by rw [add_smul, mul_smul, mul_smul]
    have hw0 : ∀ y ∈ u, 0 < (1 - r) * b y + r * (u.card : ℝ)⁻¹ := fun y hy =>
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hr1.le) (hb y hy)) (mul_pos hr0 hpos)
    have hw1 : ∑ y ∈ u, ((1 - r) * b y + r * (u.card : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hb1, hsum]
      ring
    have hx : AffineMap.lineMap v z r ∈ K.space := by
      rw [h.1, hw]
      exact L.convexHull_subset_space (hTL u hu)
        (Finset.mem_convexHull'.2 ⟨_, fun y hy => (hw0 y hy).le, hw1, rfl⟩)
    obtain ⟨s', hs', hxs'⟩ := mem_space_iff.1 hx
    obtain ⟨-, s, hs, hss⟩ := (hS s').1 hs'
    have hxs := convexHull_mono (Finset.coe_subset.2 hss) hxs'
    have hvs : v ∈ s := not_not.1 fun hvs =>
      hr (mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, hvs⟩, hxs⟩)
    obtain ⟨t, ht, hρt, hst⟩ := hρ s hs
    have hut := subset_of_pos_weights (hTL u hu) (hTL t ht) hw0 hw1 (hw ▸ hst hxs)
    rw [Finset.eq_of_subset_of_card_le hut (by rw [hT3 u hu, hT3 t ht])]
    exact hρt (Finset.mem_image_of_mem ρ hvs)
  · intro hρ s hs
    obtain ⟨t₀, ht₀, hst₀⟩ := h.2.1 s (hSK s hs)
    obtain ⟨-, t, ht, htt⟩ := (hT t₀).1 ht₀
    have hst := hst₀.trans (convexHull_mono (Finset.coe_subset.2 htt))
    exact ⟨t, ht, Finset.image_subset_iff.2 fun v hv => hρ v (K.down_closed (hSK s hs)
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)) t ht
        (hst (subset_convexHull ℝ _ hv)), hst⟩

/-- **A simplicial approximation of the identity gives anchors**, for every subdivision of a complex
made of triangles. -/
theorem isAnchored_of_isSimplicialApproximation (h : K.IsSubdivisionOf L)
    (hS : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ t ∈ S, s ⊆ t)
    (hT : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ ∃ t ∈ T, s ⊆ t) (hS3 : ∀ s ∈ S, s.card = 3)
    (hT3 : ∀ t ∈ T, t.card = 3) (hρ : IsSimplicialApproximation K L ρ id) : IsAnchored T S ρ :=
  (isAnchored_iff_forall_vertices h hS hT hS3 hT3).2 fun v hv t ht =>
    (isSimplicialApproximation_id_iff h).1 hρ v hv t
      ((hT t).2 ⟨Finset.card_pos.1 (by rw [hT3 t ht]; norm_num), t, ht, subset_rfl⟩)

/-- **Anchors are simplicial approximations of the identity**, for every subdivision of a complex
made of triangles in which no edge lies in a single triangle. -/
theorem isAnchored_iff (h : K.IsSubdivisionOf L)
    (hS : ∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ t ∈ S, s ⊆ t)
    (hT : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ ∃ t ∈ T, s ⊆ t) (hS3 : ∀ s ∈ S, s.card = 3)
    (hT3 : ∀ t ∈ T, t.card = 3) (hb : boundary T = ∅) :
    IsAnchored T S ρ ↔ IsSimplicialApproximation K L ρ id := by
  refine ⟨fun hρ => (isSimplicialApproximation_id_iff h).2 fun v hv t ht hvt => ?_,
    isAnchored_of_isSimplicialApproximation h hS hT hS3 hT3⟩
  rw [isAnchored_iff_forall_vertices h hS hT hS3 hT3] at hρ
  have key : ∀ u ∈ T, t ⊆ u → ρ v ∈ u := fun u hu htu =>
    hρ v hv u hu (convexHull_mono (Finset.coe_subset.2 htu) hvt)
  obtain ⟨-, u, hu, htu⟩ := (hT t).1 ht
  by_contra hn
  have hvu := key u hu htu
  have he : (u.erase (ρ v)).card = 2 := by rw [Finset.card_erase_of_mem hvu, hT3 u hu]
  have hte : t ⊆ u.erase (ρ v) := Finset.subset_erase.2 ⟨htu, hn⟩
  have hdeg : Canon.TriangleSurface.degree T (u.erase (ρ v)) = 1 := by
    refine Finset.card_eq_one.2 ⟨u, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨hu, Finset.erase_subset _ _⟩, fun w hw => ?_⟩⟩
    obtain ⟨hw, hew⟩ := Finset.mem_filter.1 hw
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hT3 u hu, hT3 w hw])).symm
    rw [← Finset.insert_erase hvu]
    exact Finset.insert_subset (key w hw (hte.trans hew)) hew
  have hbd : u.erase (ρ v) ∈ boundary T :=
    Finset.mem_filter.2 ⟨mem_edges.2 ⟨he, u, hu, Finset.erase_subset _ _⟩, hdeg⟩
  rw [hb] at hbd
  exact Finset.notMem_empty _ hbd

end Published2.Links.SimplicialComplex
