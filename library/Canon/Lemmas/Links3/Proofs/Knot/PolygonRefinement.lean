import Canon.Lemmas.Knot.Polygonal
import Canon.Other.Proofs.Lemmas.Knot.Polygon.Refinement
import Canon.Published3.Knot.PolygonSubdivision

/-!
# Refinements of a polygon are its subdivisions

A refinement of an embedded polygon covers the same points with edges that lie inside the old
edges; the official subdivision asks that the old vertices be among the new ones instead. For an
embedded polygon the two agree.

## Main results

* `Published3.Links.PolygonRefinement.isEmbedded_iff`: embedded polygons are the simple closed ones.
* `Published3.Links.PolygonRefinement.isRefinement_iff_isSubdivision`
-/

open Set

namespace Published3.Links.PolygonRefinement

open Canon.Polygon

/-- The next vertex of a closed polygon. -/
private theorem apply_add_one {E : Type*} {n : ℕ} {q : ℕ → E} (hq : q (n + 1) = q 0)
    (i : Fin (n + 1)) :
    q (i + 1 : Fin (n + 1)) = q (i + 1 : ℕ) := by
  rw [Fin.val_add_one]
  split_ifs with h
  · rw [h, Fin.val_last, hq]
  · rfl

section Path

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} {q : ℕ → E}

/-- The path of a closed polygon. -/
private theorem polygonPath_eq (hq : q (n + 1) = q 0) (i : Fin (n + 1)) (s : ℝ) :
    Knot.polygonPath (fun j : Fin (n + 1) => q j) (i, s) = q i + s • (q (i + 1) - q i) := by
  rw [Knot.polygonPath_apply, apply_add_one hq, AffineMap.lineMap_apply_module', add_comm]

/-- A closed polygon is embedded exactly when its path passes through no point twice. -/
theorem isEmbedded_iff (hq : q (n + 1) = q 0) : IsEmbedded (n + 1) q ↔
    InjOn (Knot.polygonPath fun j : Fin (n + 1) => q j) (univ ×ˢ Ico (0 : ℝ) 1) := by
  constructor
  · rintro h ⟨i, a⟩ ⟨-, ha⟩ ⟨j, b⟩ ⟨-, hb⟩ e
    rw [polygonPath_eq hq, polygonPath_eq hq] at e
    obtain ⟨hij, rfl⟩ := h.injective i i.2 j j.2 a ha b hb e
    rw [Fin.ext hij]
  · refine fun h => ⟨n.succ_pos, hq, fun i hi j hj a ha b hb e => ?_⟩
    have := @h (⟨i, hi⟩, a) ⟨mem_univ _, ha⟩ (⟨j, hj⟩, b) ⟨mem_univ _, hb⟩ (by
      rw [polygonPath_eq hq, polygonPath_eq hq]
      exact e)
    exact ⟨congrArg (fun x => (x.1 : ℕ)) this, congrArg Prod.snd this⟩

end Path

variable {m n : ℕ} {p q : ℕ → EuclideanSpace ℝ (Fin 3)}

/-- The points of a closed polygon are those of its path. -/
private theorem image_polygonPath (hq : q (n + 1) = q 0) :
    Knot.polygonPath (fun j : Fin (n + 1) => q j) '' (univ ×ˢ Ico (0 : ℝ) 1) =
      pointSet (n + 1) q := by
  rw [Knot.image_polygonPath, pointSet]
  ext x
  simp only [apply_add_one hq, mem_iUnion, mem_Iio, exists_prop]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩

/-- If the edges of an embedded polygon lie inside those of another one with the same points, then
the vertices of the other one are among its vertices. -/
private theorem exists_vertex (hp : IsEmbedded m p) (hq : IsEmbedded n q)
    (he : ∀ i < n, ∃ j < m, segment ℝ (q i) (q (i + 1)) ⊆ segment ℝ (p j) (p (j + 1)))
    (h : pointSet n q = pointSet m p) {j : ℕ} (hj : j < m) : ∃ i < n, q i = p j := by
  have hmem : p j ∈ pointSet n q := h ▸ mem_biUnion hj (left_mem_segment ℝ _ _)
  obtain ⟨i, hi, hji⟩ := mem_iUnion₂.1 hmem
  obtain ⟨l, hl, hil⟩ := he i hi
  obtain ⟨t, ht, hpj⟩ := segment_eq_image' ℝ (q i) (q (i + 1)) ▸ hji
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact ⟨i, hi, by simpa using hpj⟩
  rcases ht.2.eq_or_lt with rfl | ht1
  · have hpj' : q (i + 1) = p j := by simpa using hpj
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with h' | h'
    · exact ⟨0, hq.pos, by rw [← hq.closed, ← h']; exact hpj'⟩
    · exact ⟨i + 1, h', hpj'⟩
  obtain ⟨a, ha, hqa⟩ := segment_eq_image' ℝ (p l) (p (l + 1)) ▸ hil (left_mem_segment ℝ _ _)
  obtain ⟨b, hb, hqb⟩ := segment_eq_image' ℝ (p l) (p (l + 1)) ▸ hil (right_mem_segment ℝ _ _)
  simp only at hpj hqa hqb
  have hab : a ≠ b := by
    rintro rfl
    exact hq.edge_ne_zero hi (sub_eq_zero.2 (hqb.symm.trans hqa))
  have hc : 0 < a + t * (b - a) ∧ a + t * (b - a) < 1 := by
    rcases hab.lt_or_gt with h' | h'
    · constructor <;> nlinarith [ha.1, hb.2]
    · constructor <;> nlinarith [hb.1, ha.2]
  have := hp.injective j hj l hl 0 ⟨le_rfl, one_pos⟩ _ ⟨hc.1.le, hc.2⟩ (by
    rw [zero_smul, add_zero, ← hpj, ← hqa, ← hqb]
    module)
  exact absurd this.2 hc.1.ne

/-- If the vertices of an embedded polygon are among those of another one with the same points,
then the edges of the other one lie inside its edges. -/
private theorem exists_edge (hp : IsEmbedded m p) (hq : IsEmbedded n q)
    (hv : ∀ j < m, ∃ i < n, q i = p j) (h : pointSet n q = pointSet m p) {i : ℕ} (hi : i < n) :
    ∃ j < m, segment ℝ (q i) (q (i + 1)) ⊆ segment ℝ (p j) (p (j + 1)) := by
  have hclosed : ∀ x y : EuclideanSpace ℝ (Fin 3), IsClosed (segment ℝ x y) := fun x y =>
    closure_openSegment (𝕜 := ℝ) x y ▸ isClosed_closure
  -- no vertex of `p` lies inside the edge
  have hvert : ∀ j < m, p j ∉ openSegment ℝ (q i) (q (i + 1)) := by
    intro j hj hmem
    obtain ⟨k, hk, hkj⟩ := hv j hj
    obtain ⟨t, ht, htj⟩ := openSegment_eq_image' ℝ (q i) (q (i + 1)) ▸ hmem
    exact ht.1.ne (hq.injective k hk i hi 0 ⟨le_rfl, one_pos⟩ t ⟨ht.1.le, ht.2⟩ (by
      rw [zero_smul, add_zero, hkj]; exact htj.symm)).2
  have hvert' : ∀ j < m, p (j + 1) ∉ openSegment ℝ (q i) (q (i + 1)) := by
    intro j hj
    rcases (Nat.succ_le_of_lt hj).eq_or_lt with h' | h'
    · rw [show j + 1 = m from h', hp.closed]
      exact hvert 0 hp.pos
    · exact hvert _ h'
  -- so each of its points lies inside one edge of `p`
  have hpar : ∀ x ∈ openSegment ℝ (q i) (q (i + 1)), ∀ j < m, x ∈ segment ℝ (p j) (p (j + 1)) →
      ∃ t ∈ Ico (0 : ℝ) 1, p j + t • (p (j + 1) - p j) = x := by
    intro x hx j hj hxj
    obtain ⟨t, ht, rfl⟩ := segment_eq_image' ℝ (p j) (p (j + 1)) ▸ hxj
    refine ⟨t, ⟨ht.1, ht.2.lt_of_ne ?_⟩, rfl⟩
    rintro rfl
    exact hvert' j hj (by simpa using hx)
  have hsub : openSegment ℝ (q i) (q (i + 1)) ⊆ pointSet m p :=
    h ▸ (openSegment_subset_segment ℝ _ _).trans (subset_biUnion_of_mem (u := fun i =>
      segment ℝ (q i) (q (i + 1))) hi)
  obtain ⟨x, hx⟩ : (openSegment ℝ (q i) (q (i + 1))).Nonempty :=
    ⟨_, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hsub hx)
  have hdisj : ∀ y ∈ openSegment ℝ (q i) (q (i + 1)), y ∈ segment ℝ (p j) (p (j + 1)) →
      y ∉ ⋃ k ∈ Iio m \ {j}, segment ℝ (p k) (p (k + 1)) := by
    intro y hy hyj hyk
    obtain ⟨k, ⟨hk, hkj⟩, hyk⟩ := mem_iUnion₂.1 hyk
    obtain ⟨s, hs, hsy⟩ := hpar y hy j hj hyj
    obtain ⟨t, ht, hty⟩ := hpar y hy k hk hyk
    exact hkj (hp.injective k hk j hj t ht s hs (hty.trans hsy.symm)).1
  have hcover : openSegment ℝ (q i) (q (i + 1)) ⊆ segment ℝ (p j) (p (j + 1)) ∪
      ⋃ k ∈ Iio m \ {j}, segment ℝ (p k) (p (k + 1)) := by
    intro y hy
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (hsub hy)
    by_cases hkj : k = j
    · exact .inl (hkj ▸ hyk)
    · exact .inr (mem_biUnion (show k ∈ Iio m \ {j} from ⟨hk, hkj⟩) hyk)
  refine ⟨j, hj, ?_⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    (convex_openSegment (𝕜 := ℝ) (q i) (q (i + 1))).isPreconnected _ _ (hclosed _ _)
    (((finite_Iio m).subset sdiff_subset).isClosed_biUnion fun k _ => hclosed _ _) hcover
    (eq_empty_of_forall_notMem fun y hy => hdisj y hy.1 hy.2.1 hy.2.2) with h' | h'
  · rw [← closure_openSegment (q i) (q (i + 1))]
    exact closure_minimal h' (hclosed _ _)
  · exact absurd (h' hx) (hdisj x hx hxj)

/-- **Refinements are subdivisions.** For an embedded polygon `p` and a closed polygon `q`, the
polygon `q` refines `p` exactly when it is a subdivision of `p`. -/
theorem isRefinement_iff_isSubdivision (hp : IsEmbedded (m + 1) p) (hq : q (n + 1) = q 0) :
    IsRefinement (m + 1) p (n + 1) q ↔
      Published3.Knot.IsSubdivision (fun i : Fin (m + 1) => p i) fun j : Fin (n + 1) => q j := by
  rw [Published3.Knot.IsSubdivision, image_polygonPath hp.closed, image_polygonPath hq,
    ← isEmbedded_iff hp.closed, ← isEmbedded_iff hq]
  have hr : range (fun i : Fin (m + 1) => p i) ⊆ range (fun j : Fin (n + 1) => q j) ↔
      ∀ j < m + 1, ∃ i < n + 1, q i = p j := by
    refine range_subset_iff.trans ⟨fun h j hj => ?_, fun h j => ?_⟩
    · obtain ⟨i, hi⟩ := h ⟨j, hj⟩
      exact ⟨i, i.2, hi⟩
    · obtain ⟨i, hi, hij⟩ := h j j.2
      exact ⟨⟨i, hi⟩, hij⟩
  rw [hr]
  exact ⟨fun h => ⟨hp, h.isEmbedded, h.pointSet_eq, fun j hj =>
      exists_vertex hp h.isEmbedded h.exists_edge h.pointSet_eq hj⟩,
    fun ⟨_, he, hs, hv⟩ => ⟨he, fun i hi => exists_edge hp he hv hs hi, hs⟩⟩

end Published3.Links.PolygonRefinement
