/-
The faces of a triangulated simple polyhedron.
-/
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SimpleComplex.Chart
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SimpleComplex.ModelRays
import Canon.Topology.PiecewiseLinear.Shadow.GermFrame

/-!
# Faces of triangulated simple polyhedra

A triangulated simple polyhedron is a complex of dimension two in which every face lies in a
triangle.  Its disc points off the vertices are the inner points of the triangles and of the edges
that are not singular.

## Main definitions

* `FurtherTheory.SimpleComplex.thirdVertices`: the third vertices of the triangles at an edge.

## Main results

* `FurtherTheory.SimpleComplex.card_le_three`: the dimension.
* `FurtherTheory.SimpleComplex.exists_triangle`: the triangles at a face.
* `FurtherTheory.SimpleComplex.mem_discPoints_of_card`: inner points of triangles.
* `FurtherTheory.SimpleComplex.mem_discPoints_iff_of_support`: inner points of edges.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex SpineWitness

namespace FurtherTheory.SimpleComplex

/-- A triangle at an edge has a third vertex. -/
theorem exists_eq_triple {E : Type*} [DecidableEq E] {a b : E} {t : Finset E} (hab : a ≠ b)
    (ht : t.card = 3) (ha : a ∈ t) (hb : b ∈ t) : ∃ c, c ≠ a ∧ c ≠ b ∧ t = {a, b, c} := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show ((t.erase a).erase b).card = 1 by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, ht])
  have h := Finset.ext_iff.1 hc
  simp only [Finset.mem_erase, Finset.mem_singleton] at h
  refine ⟨c, ((h c).2 rfl).2.1, ((h c).2 rfl).1, ?_⟩
  ext v
  grind

section Edges

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {a b : E}

/-- The third vertices of the triangles at an edge. -/
def thirdVertices (T : SimplicialComplex ℝ E) (a b : E) : Set E :=
  {c | c ≠ a ∧ c ≠ b ∧ {a, b, c} ∈ T.faces}

/-- An edge is singular when it has three third vertices. -/
theorem isSingularEdge_iff (hab : a ≠ b) :
    T.IsSingularEdge a b ↔ 3 ≤ (thirdVertices T a b).encard := by
  have : {t | t ∈ T.faces ∧ t.card = 3 ∧ a ∈ t ∧ b ∈ t} =
      (fun c => {a, b, c}) '' thirdVertices T a b := by
    ext t
    constructor
    · rintro ⟨ht, h3, ha, hb⟩
      obtain ⟨c, hca, hcb, rfl⟩ := exists_eq_triple hab h3 ha hb
      exact ⟨c, ⟨hca, hcb, ht⟩, rfl⟩
    · rintro ⟨c, ⟨hca, hcb, hc⟩, rfl⟩
      exact ⟨hc, Finset.card_eq_three.2 ⟨a, b, c, hab, hca.symm, hcb.symm, rfl⟩, by simp, by simp⟩
  rw [IsSingularEdge, this, InjOn.encard_image]
  · exact and_iff_right hab
  · intro c hc d hd h
    have : c ∈ ({a, b, d} : Finset E) := by
      rw [← show ({a, b, c} : Finset E) = {a, b, d} from h]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact (this.resolve_left hc.1).resolve_left hc.2.1

end Edges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {s : Finset E} {a b x : E} (hT : T.faces.Finite)
  (hX : IsClosedPLSimplePolyhedron T.space)
include hT hX

/-- A triangulated simple polyhedron has dimension at most two. -/
theorem card_le_three (hs : s ∈ T.faces) : s.card ≤ 3 := by
  by_contra! hcard
  obtain ⟨hx, hsupp⟩ := support_weights_centroid hs
  obtain ⟨m, f, hm, h0, hf, hf0, hmaps, -, hev⟩ := exists_chart hX hx
  obtain ⟨-, -, q, -, -, -, -, -, hq⟩ := exists_rays hm
  have hstar := eventually_support_subset hT hx
  rw [hsupp] at hstar
  have hf' : Tendsto f (𝓝[m] 0) (𝓝[T.space] (s.centroid ℝ id)) :=
    hf0 ▸ (hf.continuousOn 0 h0).tendsto_nhdsWithin hmaps
  obtain ⟨t, ht, h1, h2⟩ := exists_segment_mem (v := q) (hev.and (hf'.eventually hstar))
    fun t ht => by simpa using (hq t ht).1
  rw [zero_add] at h1 h2
  obtain ⟨hmem, hp⟩ := hq t ht
  exact not_isPlanarAt_of_card (x := ⟨_, hmaps hmem⟩) (hcard.trans_le (Finset.card_le_card h2))
    ((mem_discPoints_iff_isPlanarAt hX _).1 ((h1 hmem).2 hp))

/-- Every face of a triangulated simple polyhedron lies in a triangle. -/
theorem exists_triangle (hs : s ∈ T.faces) : ∃ t ∈ T.faces, t.card = 3 ∧ s ⊆ t := by
  by_contra! hn
  obtain ⟨t, hst, ht, hmax⟩ := hT.exists_le_maximal hs
  have h2 : t.card ≤ 2 := by
    have := card_le_three hT hX ht
    have h3 : t.card ≠ 3 := fun h => hn t ht h hst
    omega
  obtain ⟨a, b, rfl⟩ : ∃ a b, t = {a, b} := by
    have := Finset.card_pos.2 (T.nonempty_of_mem_faces ht)
    obtain h | h : t.card = 1 ∨ t.card = 2 := by omega
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      exact ⟨a, a, by simp⟩
    · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h
      exact ⟨a, b, rfl⟩
  obtain ⟨hx, hsupp⟩ := support_weights_centroid ht
  set x := ({a, b} : Finset E).centroid ℝ id
  -- near its barycentre the complex is this face, and one weight tells its points apart
  have hU : {z | (weights T z).support = {a, b}} ∈ 𝓝[T.space] x := by
    filter_upwards [eventually_support_subset hT hx, self_mem_nhdsWithin] with z hz hzT
    rw [hsupp] at hz
    exact (hmax (weights_spec hzT).2.2.1 hz).antisymm hz
  have hinj : ∀ z ∈ T.space, ∀ z' ∈ T.space, (weights T z).support = {a, b} →
      (weights T z').support = {a, b} → weights T z a = weights T z' a → z = z' := by
    intro z hz z' hz' h h' e
    have hw : ∀ z, (weights T z).support = {a, b} → ∀ v, v ∉ ({a, b} : Finset E) →
        weights T z v = 0 := fun z h v hv => Finsupp.notMem_support_iff.1 (h ▸ hv)
    have h1 := (weights_spec hz).2.1
    have h1' := (weights_spec hz').2.1
    rw [coordSum_eq_sum (hw z h)] at h1
    rw [coordSum_eq_sum (hw z' h')] at h1'
    have he : weights T z = weights T z' := by
      ext v
      by_cases hv : v ∈ ({a, b} : Finset E)
      · rcases eq_or_ne a b with rfl | hab
        · obtain rfl : v = a := by simpa using hv
          exact e
        · rw [Finset.sum_pair hab] at h1 h1'
          grind
      · rw [hw z h v hv, hw z' h' v hv]
    rw [← (weights_spec hz).2.2.2, he, (weights_spec hz').2.2.2]
  have hd : x ∈ discPoints T.space := by
    refine (mem_discPoints_iff_isPlanarAt hX ⟨x, hx⟩).2
      ⟨_, (preimage_coe_mem_nhds_subtype (a := ⟨x, hx⟩)).2 hU, fun z => (weights T z a, 0), ?_,
        fun z hz z' hz' e => ?_⟩
    · exact ((continuousOn_iff_continuous_domRestrict.1 (continuousOn_weights hT a)).prodMk
        continuous_const).continuousOn
    · exact Subtype.ext (hinj z z.2 z' z'.2 hz hz' (congrArg Prod.fst e))
  obtain ⟨g, ρ, hρ, hg, hgi, hg0, hm, -⟩ := exists_disc_chart hd hU
  refine not_isPlanarAt (fun p => (weights T (g p) a, (0 : ℝ))) (fun r => (weights T x a, r))
    (Metric.ball_mem_nhds 0 hρ) ?_ (fun p hp q hq e => ?_)
    (congrArg (fun z => (weights T z a, _)) hg0) (by fun_prop) rfl one_pos
    (fun r hr _ p _ e => hr.ne (congrArg Prod.snd e))
    ⟨univ, univ_mem, id, continuousOn_id, injOn_id _⟩
  · exact ((continuousOn_weights hT a).comp hg fun p hp => (hm hp).1).prodMk continuousOn_const
  · exact hgi hp hq (hinj _ (hm hp).1 _ (hm hq).1 (hm hp).2 (hm hq).2 (congrArg Prod.fst e))

/-- The inner points of triangles are disc points. -/
theorem mem_discPoints_of_card (hx : x ∈ T.space) (h : (weights T x).support.card = 3) :
    x ∈ discPoints T.space := by
  obtain ⟨a, b, c, hab, hac, hbc, hs⟩ := Finset.card_eq_three.1 h
  have : Nontrivial E := ⟨a, b, hab⟩
  have : Infinite E := Module.Free.infinite ℝ E
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset {a, b, c}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  refine (mem_discPoints_iff_isPlanarAt hX ⟨x, hx⟩).2 (isPlanarAt_of_star hT hab (Ne.symm hd.2.2)
    ⟨hac.symm, hbc.symm⟩ ⟨hd.1, hd.2.1⟩ fun t ht hst => .inl ?_)
  rw [← hs, Finset.eq_of_subset_of_card_le hst (h ▸ card_le_three hT hX ht)]

/-- The inner points of an edge are disc points if and only if it is not singular. -/
theorem mem_discPoints_iff_of_support (hx : x ∈ T.space) (hab : a ≠ b)
    (h : (weights T x).support = {a, b}) : x ∈ discPoints T.space ↔ ¬T.IsSingularEdge a b := by
  rw [mem_discPoints_iff_isPlanarAt hX ⟨x, hx⟩, isSingularEdge_iff hab]
  constructor
  · intro hp h3
    obtain ⟨t, ht, h3⟩ := exists_subset_encard_eq h3
    obtain ⟨c, d, e, hcd, hce, hde, rfl⟩ := encard_eq_three.1 h3
    obtain ⟨hc, hd, he⟩ : c ∈ thirdVertices T a b ∧ d ∈ thirdVertices T a b ∧
      e ∈ thirdVertices T a b := ⟨ht (by simp), ht (by simp), ht (by simp)⟩
    have hf (c) (hc : c ∈ thirdVertices T a b) : insert c (weights T x).support ∈ T.faces := by
      rw [h]
      convert hc.2.2 using 1
      ext v
      simp
      tauto
    exact not_isPlanarAt_of_moves (x := ⟨x, hx⟩) (a := a) (b := b) (q := a) (by simp [h])
      (by simp [h]) (by simp [h]) hab hcd ⟨hc.1, hc.2.1⟩ ⟨hd.1, hd.2.1⟩ (hf c hc) (hf d hd)
      (hf e he) (.inl ⟨rfl, he.1, he.2.1, hce.symm, hde.symm⟩) hp
  · intro h3
    have : Nontrivial E := ⟨a, b, hab⟩
    have : Infinite E := Module.Free.infinite ℝ E
    have hinf : ({a, b}ᶜ : Set E).encard = ⊤ := (toFinite {a, b}).infinite_compl.encard_eq
    have hle : (thirdVertices T a b).encard ≤ 2 := Order.le_of_lt_add_one (not_le.1 h3)
    have hsub : thirdVertices T a b ⊆ {a, b}ᶜ := fun c hc => by simp [hc.1, hc.2.1]
    obtain ⟨r, hr, hrt, h2⟩ := exists_superset_subset_encard_eq hsub hle (hinf ▸ le_top)
    obtain ⟨c, d, hcd, rfl⟩ := encard_eq_two.1 h2
    have hc := hrt (mem_insert c _)
    have hd := hrt (mem_insert_of_mem c rfl)
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hc hd
    refine isPlanarAt_of_star hT hab hcd hc hd fun t ht hst => ?_
    rw [h, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hst
    rcases (card_le_three hT hX ht).lt_or_eq with h' | h'
    · refine .inl ?_
      rw [← Finset.eq_of_subset_of_card_le (Finset.insert_subset hst.1
        (Finset.singleton_subset_iff.2 hst.2)) (by rw [Finset.card_pair hab]; omega)]
      exact Finset.insert_subset_insert _ (by simp)
    · obtain ⟨e, hea, heb, rfl⟩ := exists_eq_triple hab h' hst.1 hst.2
      rcases hr ⟨hea, heb, ht⟩ with rfl | rfl
      exacts [.inl subset_rfl, .inr subset_rfl]

end FurtherTheory.SimpleComplex
