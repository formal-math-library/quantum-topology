/-
The boundary of a triangulated simple polyhedron.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SimpleComplex.Faces
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# Simple polyhedra without boundary have no free edges

Near an inner point of an edge in one triangle the polyhedron is a half plane, in which the point
has no disc neighbourhood.

## Main results

* `FurtherTheory.SimpleComplex.space_boundary_eq_empty`: the free edges of a triangulated simple
  polyhedron without boundary form the empty complex.
* `FurtherTheory.SimpleComplex.isEmpty_boundary`: the same for closed surfaces.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex

namespace FurtherTheory.SimpleComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : SimplicialComplex ℝ E}

/-- An inner point of an edge in one triangle has no disc neighbourhood. -/
theorem notMem_discPoints_of_free [DecidableEq E] (hT : T.faces.Finite) {a b c x : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hx : x ∈ T.space)
    (h : (weights T x).support = {a, b})
    (hc : ∀ s ∈ T.faces, {a, b} ⊆ s → s ⊆ {a, b, c}) : x ∉ discPoints T.space := by
  intro hd
  have hU : {z | (weights T z).support ⊆ {a, b, c}} ∈ 𝓝[T.space] x := by
    filter_upwards [eventually_support_subset hT hx, self_mem_nhdsWithin] with z hz hzT
    exact hc _ (weights_spec hzT).2.2.1 (h ▸ hz)
  obtain ⟨g, ρ, hρ, hg, hgi, hg0, hm, -⟩ := exists_disc_chart hd hU
  -- two weights tell the points apart
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (weights T (g p) a, weights T (g p) c)
  have hf : ContinuousOn f (Metric.ball 0 ρ) :=
    ((continuousOn_weights hT a).comp hg fun p hp => (hm hp).1).prodMk
      ((continuousOn_weights hT c).comp hg fun p hp => (hm hp).1)
  have hfi : InjOn f (Metric.ball 0 ρ) := fun p hp q hq e => by
    refine hgi hp hq ?_
    have hw : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) ρ, ∀ v, v ∉ ({a, b, c} : Finset E) →
        weights T (g p) v = 0 := fun p hp v hv =>
      Finsupp.notMem_support_iff.1 fun h => hv ((hm hp).2 h)
    have h1 : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) ρ,
        weights T (g p) a + (weights T (g p) b + weights T (g p) c) = 1 := fun p hp => by
      rw [← (weights_spec (hm hp).1).2.1, coordSum_eq_sum (hw p hp),
        Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
    have ea := congrArg Prod.fst e
    have ec := congrArg Prod.snd e
    simp only [f] at ea ec
    have he : weights T (g p) = weights T (g q) := by
      ext v
      by_cases hv : v ∈ ({a, b, c} : Finset E)
      · have := h1 p hp
        have := h1 q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        exacts [ea, by linarith, ec]
      · rw [hw p hp v hv, hw q hq v hv]
    rw [← (weights_spec (hm hp).1).2.2.2, he, (weights_spec (hm hq).1).2.2.2]
  have hint := Brouwer.mem_interior_image_of_injOn rfl hf hfi
    (mem_interior_iff_mem_nhds.2 (Metric.ball_mem_nhds 0 hρ))
  have h0 : f 0 = (weights T x a, 0) := by
    refine Prod.ext (by simp [f, hg0]) ?_
    simp only [f, hg0]
    exact Finsupp.notMem_support_iff.1 (by simp [h, hac.symm, hbc.symm])
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (weights T x a, -t) ∈ f '' Metric.ball 0 ρ := by
    have hcont : Continuous fun t : ℝ => (weights T x a, -t) := by fun_prop
    refine nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds ?_)
    simpa [h0] using mem_interior_iff_mem_nhds.1 hint
  obtain ⟨t, ⟨p, hp, e⟩, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  have h1 := (weights_spec (hm hp).1).1 c
  have h2 : weights T (g p) c = -t := congrArg Prod.snd e
  have h3 : (0 : ℝ) < t := ht
  linarith

/-- **A simple polyhedron without boundary has no free edges.** -/
theorem space_boundary_eq_empty (hT : T.faces.Finite) (hX : IsClosedPLSimplePolyhedron T.space) :
    (T.boundary 2).space = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨s, ⟨-, u, hu, -, h2, w, ⟨hw, huw, h3⟩, hw'⟩, -⟩ := mem_space_iff.1 hx
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
  obtain ⟨c, hca, hcb, rfl⟩ := exists_eq_triple hab h3 (huw (by simp)) (huw (by simp))
  obtain ⟨hm, hs⟩ := support_weights_centroid hu
  refine notMem_discPoints_of_free hT hab hca.symm hcb.symm hm hs (fun s hs hsu => ?_)
    ((mem_discPoints_iff_of_support hT hX hm hab hs).2 fun h => ?_)
  · obtain ⟨t, ht, ht3, hst⟩ := exists_triangle hT hX hs
    exact hst.trans (hw' t ⟨ht, hsu.trans hst, ht3⟩).subset
  · have hsub : thirdVertices T a b ⊆ {c} := fun d ⟨hda, hdb, hd⟩ => by
      have e := hw' {a, b, d} ⟨hd, Finset.insert_subset_insert _ (by simp),
        Finset.card_eq_three.2 ⟨a, b, d, hab, hda.symm, hdb.symm, rfl⟩⟩
      have : d ∈ ({a, b, c} : Finset E) := e ▸ by simp
      simpa [hda, hdb] using this
    have := ((isSingularEdge_iff hab).1 h).trans (encard_le_encard hsub)
    simp at this

/-- **A triangulated closed surface has no free edges.** -/
theorem isEmpty_boundary (hT : T.faces.Finite) (h : discPoints T.space = T.space) :
    IsEmpty (T.boundary 2).space := by
  refine isEmpty_coe_sort.2 ((eq_empty_or_nonempty T.space).elim (fun h0 => ?_) fun hX =>
    space_boundary_eq_empty hT ⟨hX, ⟨T, hT, rfl⟩, fun y hy => .inl (h.symm.subset hy).2⟩)
  exact eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨s, hs, hx⟩ := mem_space_iff.1 hx
    exact h0.subset (T.convexHull_subset_space hs.1 hx)

end FurtherTheory.SimpleComplex
