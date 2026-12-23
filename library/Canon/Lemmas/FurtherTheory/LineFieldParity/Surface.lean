/-
Pairs over the boundary circles of a triangulated surface.
-/
import Canon.Lemmas.FurtherTheory.LineFieldParity.Circles
import Canon.Lemmas.FurtherTheory.SurfaceLinks
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# Pairs over the boundary of a surface

A continuous family of pairs over a compact triangulated surface has no continuous point over an
even number of its boundary circles: round each triangle the labels of the vertices change an even
number of times, and each inner edge lies in two triangles.

## Main results

* `LineFieldParity.sum_change_boundary`: the changes along the boundary.
* `LineFieldParity.even_ncard_circles`: the parity.
-/

open Set Topology Geometry

namespace LineFieldParity

variable {Y E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [DecidableEq Y]
  [TopologicalSpace E] [T2Space E] {Q : Y × ℝ → Sym2 E} {J : Set ℝ} {r : ℝ} {q : Y → E}

/-- The labels change an even number of times along the edges that lie in one triangle only, if
each edge lies in one or two. -/
theorem sum_change_boundary {T G G₂ : Finset (Finset Y)} (hT : ∀ t ∈ T, t.card = 3)
    (hG : ∀ e ∈ G, (T.filter (e ⊆ ·)).card = 1) (hG₂ : ∀ e ∈ G₂, (T.filter (e ⊆ ·)).card = 2)
    (hGG : ∀ t ∈ T, ∀ e ∈ t.powersetCard 2, e ∈ G ∪ G₂) (hc : ∀ e ∈ G ∪ G₂, e.card = 2)
    (hQ : ∀ t ∈ T, IsPairFamilyOn Q (convexHull ℝ (t : Set Y) ×ˢ J)) (hJ : Convex ℝ J)
    (hr : r ∈ J) (hq : ∀ t ∈ T, ∀ v ∈ t, q v ∈ Q (v, r)) : ∑ e ∈ G, change Q J r q e = 0 := by
  have hdis : Disjoint G G₂ := Finset.disjoint_left.2 fun e h1 h2 => by
    have := (hG e h1).symm.trans (hG₂ e h2)
    omega
  have h0 : ∑ t ∈ T, ∑ e ∈ t.powersetCard 2, change Q J r q e = 0 :=
    Finset.sum_eq_zero fun t ht => sum_change_triangle (hT t ht) (hQ t ht) hJ hr (hq t ht)
  rw [Finset.sum_comm' (t' := G ∪ G₂) (s' := fun e => T.filter (e ⊆ ·)) fun t e => ?_,
    Finset.sum_union hdis] at h0
  · simp only [Finset.sum_const] at h0
    rw [Finset.sum_congr rfl fun e he => by rw [hG e he, one_nsmul],
      Finset.sum_eq_zero (s := G₂) fun e he => by
        rw [hG₂ e he, two_nsmul, CharTwo.add_self_eq_zero], add_zero] at h0
    exact h0
  · rw [Finset.mem_powersetCard, Finset.mem_filter]
    constructor
    · exact fun ⟨ht, he, h2⟩ => ⟨⟨ht, he⟩, hGG t ht e (Finset.mem_powersetCard.2 ⟨he, h2⟩)⟩
    · exact fun ⟨⟨ht, he⟩, h2⟩ => ⟨ht, he, hc e h2⟩

/-- A complex of circles has finitely many components. -/
theorem IsCycles.finite_components {B : SimplicialComplex ℝ Y} {G : Finset (Finset Y)}
    (h : IsCycles B G) : {K | ∃ y ∈ B.space, K = connectedComponentIn B.space y}.Finite := by
  refine (G.finite_toSet.biUnion fun e _ => e.finite_toSet.image
    (connectedComponentIn B.space)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
  obtain ⟨e, he, hse⟩ := h.cover s hs
  obtain ⟨v, hv⟩ := B.nonempty_of_mem_faces (h.edge e he).1
  exact mem_iUnion₂.2 ⟨e, he, v, hv, (connectedComponentIn_eq (hull_subset_component
    (h.edge e he).1 (convexHull_mono (Finset.coe_subset.2 hse) hys) (mem_connectedComponentIn hy)
    (subset_convexHull _ _ hv))).symm⟩

/-- **Parity.**  If the labels change an even number of times along the edges of a complex of
circles, the pairs have no continuous point over an even number of them. -/
theorem IsCycles.even_ncard {B : SimplicialComplex ℝ Y} {G : Finset (Finset Y)} (h : IsCycles B G)
    (hQ : IsPairFamilyOn Q (B.space ×ˢ J)) (hJ : Convex ℝ J) (hr : r ∈ J)
    (hq : ∀ e ∈ G, ∀ v ∈ e, q v ∈ Q (v, r)) (h0 : ∑ e ∈ G, change Q J r q e = 0) :
    Even {K | (∃ y ∈ B.space, K = connectedComponentIn B.space y) ∧
      ¬∃ a, IsPointOf Q (K ×ˢ J) a}.ncard := by
  classical
  choose! v hv using fun e (he : e ∈ G) => B.nonempty_of_mem_faces (h.edge e he).1
  have hvB : ∀ e ∈ G, v e ∈ B.space := fun e he => B.subset_space (h.edge e he).1 (hv e he)
  have hset : {K | (∃ y ∈ B.space, K = connectedComponentIn B.space y) ∧
      ¬∃ a, IsPointOf Q (K ×ˢ J) a} =
      ↑(h.finite_components.toFinset.filter fun K => ¬∃ a, IsPointOf Q (K ×ˢ J) a) := by
    ext K
    simp
  rw [hset, ncard_coe_finset, ← ZMod.natCast_eq_zero_iff_even, Finset.card_filter, Nat.cast_sum,
    ← h0, ← Finset.sum_fiberwise_of_maps_to (t := h.finite_components.toFinset)
      (g := fun e => connectedComponentIn B.space (v e))
      fun e he => h.finite_components.mem_toFinset.2 ⟨v e, hvB e he, rfl⟩]
  refine Finset.sum_congr rfl fun K hK => ?_
  obtain ⟨y, hy, rfl⟩ := h.finite_components.mem_toFinset.1 hK
  have hfil : G.filter (fun e => connectedComponentIn B.space (v e) =
      connectedComponentIn B.space y) =
      G.filter (∀ u ∈ ·, u ∈ connectedComponentIn B.space y) := by
    refine Finset.filter_congr fun e he => ⟨fun h' u hu => ?_, fun h' => ?_⟩
    · rw [← h']
      exact hull_subset_component (h.edge e he).1 (subset_convexHull _ _ (hv e he))
        (mem_connectedComponentIn (hvB e he)) (subset_convexHull _ _ hu)
    · exact (connectedComponentIn_eq (h' _ (hv e he))).symm
  have hiff := h.exists_isPointOf_iff hy hQ hJ hr hq
  rw [hfil]
  by_cases hM : ∃ a, IsPointOf Q (connectedComponentIn B.space y ×ˢ J) a
  · rw [if_neg (not_not_intro hM), Nat.cast_zero, hiff.1 hM]
  · rw [if_pos hM, Nat.cast_one]
    exact ((by decide : ∀ c : ZMod 2, c ≠ 0 → 1 = c) _ (mt hiff.2 hM))

variable {C : SimplicialComplex ℝ Y}

open Classical in
/-- The triangles of a finite complex. -/
noncomputable def triangles (hC : C.faces.Finite) : Finset (Finset Y) :=
  hC.toFinset.filter (·.card = 3)

open Classical in
/-- The edges of a finite complex that lie in `n` triangles. -/
noncomputable def edgesIn (hC : C.faces.Finite) (n : ℕ) : Finset (Finset Y) :=
  hC.toFinset.filter fun e => e.card = 2 ∧ ((triangles hC).filter (e ⊆ ·)).card = n

omit [DecidableEq Y] in
theorem mem_triangles {hC : C.faces.Finite} {t : Finset Y} :
    t ∈ triangles hC ↔ t ∈ C.faces ∧ t.card = 3 := by
  simp [triangles]

theorem mem_edgesIn {hC : C.faces.Finite} {e : Finset Y} {n : ℕ} :
    e ∈ edgesIn hC n ↔ e ∈ C.faces ∧ e.card = 2 ∧ ((triangles hC).filter (e ⊆ ·)).card = n := by
  simp [edgesIn]

theorem card_triangles {hC : C.faces.Finite} {v w : Y} :
    ((triangles hC).filter ({v, w} ⊆ ·)).card =
      {t | t ∈ C.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard := by
  rw [← ncard_coe_finset]
  congr 1
  ext t
  simp [mem_triangles, Finset.insert_subset_iff, and_assoc]

/-- The boundary of a surface is a complex of circles. -/
theorem isCycles_boundary (hC : C.IsCombinatorialManifoldWithBoundary 2) :
    IsCycles (C.boundary 2) (edgesIn hC.1 1) := by
  have hone : ∀ e : Finset Y, ((triangles hC.1).filter (e ⊆ ·)).card = 1 ↔
      ∃! w, w ∈ C.faces ∧ e ⊆ w ∧ w.card = 3 := fun e => by
    rw [Finset.card_eq_one, Finset.singleton_iff_unique_mem]
    refine existsUnique_congr fun w => ?_
    rw [Finset.mem_filter, mem_triangles]
    tauto
  refine ⟨fun e he => ?_, fun s ⟨_, u, hu, hsu, hu2, h⟩ =>
    ⟨u, mem_edgesIn.2 ⟨hu, hu2, (hone u).2 h⟩, hsu⟩, fun e he v hv => ?_⟩
  · obtain ⟨heC, he2, h⟩ := mem_edgesIn.1 he
    exact ⟨⟨heC, e, heC, subset_rfl, he2, (hone e).1 h⟩, he2⟩
  · have hcard : ((edgesIn hC.1 1).filter (v ∈ ·)).card = {w | v ≠ w ∧ {v, w} ∈ C.faces ∧
        {t | t ∈ C.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard = 1}.ncard := by
      have hinj : InjOn (fun w => ({v, w} : Finset Y)) {w | v ≠ w ∧ {v, w} ∈ C.faces ∧
          {t | t ∈ C.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.ncard = 1} := fun w hw w' _ h => by
        have : w ∈ ({v, w'} : Finset Y) := by simp [← show ({v, w} : Finset Y) = {v, w'} from h]
        exact Finset.mem_singleton.1 ((Finset.mem_insert.1 this).resolve_left hw.1.symm)
      rw [← ncard_coe_finset, ← hinj.ncard_image]
      congr 1
      ext e'
      constructor
      · intro h
        obtain ⟨h, hv'⟩ := Finset.mem_filter.1 h
        obtain ⟨he', h2, h1⟩ := mem_edgesIn.1 h
        obtain ⟨w, hvw, rfl⟩ : ∃ w, v ≠ w ∧ {v, w} = e' := by
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
          rcases (by simpa using hv' : v = a ∨ v = b) with rfl | rfl
          exacts [⟨b, hab, rfl⟩, ⟨a, hab.symm, Finset.pair_comm _ _⟩]
        exact ⟨w, ⟨hvw, he', card_triangles.symm.trans h1⟩, rfl⟩
      · rintro ⟨w, ⟨hvw, he', h1⟩, rfl⟩
        exact Finset.mem_filter.2 ⟨mem_edgesIn.2 ⟨he', Finset.card_pair hvw,
          card_triangles.trans h1⟩, Finset.mem_insert_self _ _⟩
    rw [hcard]
    refine (FurtherTheory.SurfaceLinks.ncard_boundary_edges hC v).resolve_left fun h => ?_
    rw [h, Finset.card_eq_zero] at hcard
    exact Finset.notMem_empty e (hcard ▸ Finset.mem_filter.2 ⟨he, hv⟩)

/-- **Parity on a surface.**  A continuous family of pairs over a triangulated surface has no
continuous point over an even number of boundary circles. -/
theorem even_ncard_circles (hC : C.IsCombinatorialManifoldWithBoundary 2)
    (hQ : IsPairFamilyOn Q (C.space ×ˢ J)) (hJ : Convex ℝ J) (hr : r ∈ J) :
    Even {K | (∃ y ∈ (C.boundary 2).space, K = connectedComponentIn (C.boundary 2).space y) ∧
      ¬∃ a, IsPointOf Q (K ×ˢ J) a}.ncard := by
  have hq : ∀ v, (Quot.out (Q (v, r))).1 ∈ Q (v, r) := fun v => Sym2.out_fst_mem _
  have hB : (C.boundary 2).space ⊆ C.space := fun y hy => by
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.1 hy
    exact C.convexHull_subset_space ht.1 hyt
  refine (isCycles_boundary hC).even_ncard (hQ.mono (prod_mono_left hB)) hJ hr
    (fun e _ v _ => hq v) (sum_change_boundary (T := triangles hC.1) (G₂ := edgesIn hC.1 2)
      (fun t ht => (mem_triangles.1 ht).2) (fun e he => (mem_edgesIn.1 he).2.2)
      (fun e he => (mem_edgesIn.1 he).2.2) (fun t ht e he => ?_) (fun e he => ?_)
      (fun t ht => hQ.mono (prod_mono_left (C.convexHull_subset_space (mem_triangles.1 ht).1))) hJ
      hr fun t _ v _ => hq v)
  · obtain ⟨het, he2⟩ := Finset.mem_powersetCard.1 he
    obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 he2
    have hf := C.down_closed (mem_triangles.1 ht).1 het (Finset.insert_nonempty _ _)
    rcases FurtherTheory.SurfaceLinks.ncard_triangles hC hvw hf with h | h
    exacts [Finset.mem_union_left _ (mem_edgesIn.2 ⟨hf, he2, card_triangles.trans h⟩),
      Finset.mem_union_right _ (mem_edgesIn.2 ⟨hf, he2, card_triangles.trans h⟩)]
  · rcases Finset.mem_union.1 he with h | h
    exacts [(mem_edgesIn.1 h).2.1, (mem_edgesIn.1 h).2.1]

end LineFieldParity
