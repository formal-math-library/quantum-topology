import Canon.Lemmas.Links2.Proofs.PlanePolygon.CornerTriangle
import Canon.Lemmas.Links2.Proofs.PlanePolygon.Inside

/-!
# Ears of simple polygons

In the proofs a corner of a simple polygon is an ear when its triangle meets the polygon in the two
sides at the corner only and the polygon winds round the points inside the triangle. Officially it
is an ear when the open segment between its two neighbours runs inside the polygon.

## Main statements

* `Published2.Links.PlanePolygon.isEar_iff`: for simple polygons both are the same.
-/

open Complex Set Canon.PlanePolygon

noncomputable section

namespace Published2.Links.PlanePolygon

variable {n : ℕ} {P : ℤ → ℂ} {i : ℤ}

/-- The segment between the neighbours of an ear runs inside the polygon. -/
theorem openSegment_subset_inside (h : IsSimple n P) (e : Canon.PlanePolygon.IsEar n P i) :
    openSegment ℝ (P (i - 1)) (P (i + 1)) ⊆ Jordan.inside (boundary n P) := by
  intro q hq
  have hT : q ∈ Canon.PlanePolygon.cornerTriangle P i :=
    segment_subset_triangle e.cross_ne
      ((segment_symm ℝ _ _).subset (openSegment_subset_segment ℝ _ _ hq))
  have hU : 0 < coordU (P (i - 1)) (P i) (P (i + 1)) q ∧
      0 < coordW (P (i - 1)) (P i) (P (i + 1)) q := by
    rw [openSegment_eq_image'] at hq
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hq
    simp only [Complex.real_smul]
    rw [coordU_combo, coordW_combo, (coord_corner_u e.cross_ne).1, (coord_corner_w e.cross_ne).1,
      (coord_corner_u e.cross_ne).2.1, (coord_corner_w e.cross_ne).2.1]
    exact ⟨by linarith, by linarith⟩
  have hK : q ∉ boundary n P := fun hK => by
    rcases e.triangle_inter q hT hK with hm | hm <;> rw [edge_eq_segment] at hm
    · rw [sub_add_cancel] at hm
      exact hU.2.ne' (coordW_eq_zero_of_mem e.cross_ne hm)
    · exact hU.1.ne' (coordU_eq_zero_of_mem e.cross_ne hm)
  rw [mem_inside_iff h hK]
  refine winding_ne_zero_of_mem_closure (by simpa using h.periodic 0) e.winding_ne
    (disjoint_left.2 fun p hp hpK => ?_) (triangle_subset_closure e.cross_ne hT) hK
  exact cornerInside_disjoint e.cross_ne hp (e.triangle_inter p (openTriangle_subset hp) hpK)

/-- Three successive vertices of a simple polygon are not in line if the segment between the outer
ones runs inside the polygon. -/
theorem cross_ne_zero (h : IsSimple n P)
    (hs : openSegment ℝ (P (i - 1)) (P (i + 1)) ⊆ Jordan.inside (boundary n P)) :
    cross (P (i - 1) - P i) (P (i + 1) - P i) ≠ 0 := by
  intro hc
  obtain ⟨r, hr, he⟩ := h.exists_neg_of_cross_eq_zero hc
  have h1 : (0 : ℝ) < 1 - r := by linarith
  have h1' : (1 : ℂ) - r ≠ 0 := by exact_mod_cast h1.ne'
  refine (hs (?_ : P i ∈ _)).1 (h.edge_subset_boundary i (left_mem_edge P i))
  refine ⟨-r / (1 - r), 1 / (1 - r), div_pos (by linarith) h1, by positivity,
    by field_simp; ring, ?_⟩
  simp only [Complex.real_smul]
  push_cast
  field_simp
  linear_combination he

/-- A point of a simple polygon is on one of the two sides at a corner or on the arc of the other
sides. -/
theorem mem_arc_of_notMem (h : IsSimple n P) {q : ℂ} (hq : q ∈ boundary n P)
    (h1 : q ∉ edge P (i - 1)) (h2 : q ∉ edge P i) : q ∈ arc P (i + 1) (n - 2) := by
  have hn := h.three_le
  obtain ⟨j, hj⟩ := h.mem_boundary_iff.1 hq
  have hpos : (0 : ℤ) < n := by omega
  set d := (j - (i + 1)) % (n : ℤ) with hd
  have hd0 : 0 ≤ d := Int.emod_nonneg _ hpos.ne'
  have hdn : d < n := Int.emod_lt_of_pos _ hpos
  have he : edge P (i + 1 + d) = edge P j := by
    refine h.edge_eq_of_dvd (i := j) (j := i + 1 + d) ⟨-((j - (i + 1)) / n), ?_⟩
    rw [hd, Int.emod_def]
    ring
  rw [← he] at hj
  refine mem_arc.2 ⟨d, ⟨hd0, ?_⟩, hj⟩
  by_contra! hc
  have : d = n - 2 ∨ d = n - 1 := by omega
  rcases this with e | e
  · refine h1 ?_
    rwa [e, h.edge_eq_of_dvd (i := i - 1) (j := i + 1 + (n - 2)) ⟨1, by ring⟩] at hj
  · refine h2 ?_
    rwa [e, h.edge_eq_of_dvd (i := i) (j := i + 1 + (n - 1)) ⟨1, by ring⟩] at hj

/-- The inner points of the arc of the other sides are not on the two sides at a corner. -/
theorem notMem_of_mem_arc (h : IsSimple n P) {q : ℂ} (hq : q ∈ arc P (i + 1) (n - 2))
    (h1 : q ≠ P (i + 1)) (h2 : q ≠ P (i - 1)) : q ∉ edge P (i - 1) ∧ q ∉ edge P i := by
  have hn := h.three_le
  obtain ⟨j, ⟨hj0, hj1⟩, hj⟩ := mem_arc.1 hq
  have hno : ∀ c : ℤ, 0 < c → c < n → ¬ (n : ℤ) ∣ c := fun c h0 hc hd =>
    absurd (Int.le_of_dvd h0 hd) (by omega)
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rcases h.edge_inter hm hj with hd | ⟨hd, -⟩ | ⟨-, e⟩
    · exact hno _ (by omega) (by omega) hd
    · exact hno _ (by omega) (by omega) hd
    · exact h2 e
  · rcases h.edge_inter hm hj with hd | ⟨-, e⟩ | ⟨hd, -⟩
    · exact hno _ (by omega) (by omega) hd
    · exact h1 e
    · exact hno _ (by omega) (by omega) hd

/-- A point of a triangle off the open triangle is on one of its sides. -/
theorem mem_segment_of_notMem_openTriangle {u v w q : ℂ} (h : cross (u - v) (w - v) ≠ 0)
    (hq : q ∈ triangle u v w) (h0 : q ∉ openTriangle u v w) :
    q ∈ segment ℝ u v ∨ q ∈ segment ℝ v w ∨ q ∈ segment ℝ u w := by
  obtain ⟨hU, hW, hV⟩ := hq
  have hV' : 0 ≤ 1 - coordU u v w q - coordW u v w q := hV
  rcases hU.eq_or_lt with e | hU'
  · exact .inr (.inl (mem_segment_of_coordU_eq_zero h e.symm hW (by linarith)))
  rcases hW.eq_or_lt with e | hW'
  · exact .inl ((segment_symm ℝ _ _).subset
      (mem_segment_of_coordW_eq_zero h e.symm hU (by linarith)))
  rcases hV'.eq_or_lt with e | hV''
  · refine .inr (.inr ⟨coordU u v w q, coordW u v w q, hU, hW, by linarith, ?_⟩)
    conv_rhs => rw [eq_add_coord h q]
    have e' : coordW u v w q = 1 - coordU u v w q := by linarith
    simp only [Complex.real_smul, e']
    push_cast
    ring
  · exact absurd ⟨hU', hW', hV''⟩ h0

/-- **The corner of a polygon that can be cut off.** If the segment between the neighbours of a
vertex of a simple polygon runs inside the polygon, the closed triangle at the vertex meets the
polygon in the two sides at the vertex only. -/
theorem triangle_inter (h : IsSimple n P)
    (hs : openSegment ℝ (P (i - 1)) (P (i + 1)) ⊆ Jordan.inside (boundary n P)) {q : ℂ}
    (hq : q ∈ Canon.PlanePolygon.cornerTriangle P i) (hK : q ∈ boundary n P) :
    q ∈ edge P (i - 1) ∪ edge P i := by
  have hc := cross_ne_zero h hs
  have hn := h.three_le
  by_contra hne
  rw [mem_union, not_or] at hne
  have e1 : edge P (i - 1) = segment ℝ (P (i - 1)) (P i) := by
    rw [edge_eq_segment, sub_add_cancel]
  have e2 : P (i + 1 + ((n - 2 : ℕ) : ℤ)) = P (i - 1) :=
    h.apply_eq_apply_of_dvd ⟨1, by push_cast [Nat.cast_sub (by omega : 2 ≤ n)]; ring⟩
  -- the sides of the triangle miss the inner points of the arc
  have hmiss : ∀ p ∈ arc P (i + 1) (n - 2), p ≠ P (i + 1) → p ≠ P (i - 1) →
      p ∉ segment ℝ (P (i - 1)) (P i) ∧ p ∉ segment ℝ (P i) (P (i + 1)) ∧
        p ∉ segment ℝ (P (i - 1)) (P (i + 1)) := fun p hp h1 h2 => by
    obtain ⟨h3, h4⟩ := notMem_of_mem_arc h hp h1 h2
    rw [e1] at h3
    rw [edge_eq_segment] at h4
    refine ⟨h3, h4, fun h5 => ?_⟩
    have hpK : p ∈ boundary n P := by
      obtain ⟨j, -, hj⟩ := mem_arc.1 hp
      exact h.edge_subset_boundary _ hj
    exact (hs (mem_openSegment_of_ne_left_right h2.symm h1.symm h5)).1 hpK
  have hend : ∀ {p : ℂ}, p ∉ edge P (i - 1) → p ∉ edge P i → p ≠ P (i + 1) ∧ p ≠ P (i - 1) :=
    fun {p} h1 h2 => ⟨fun e => h2 (e ▸ right_mem_edge P i), fun e => h1 (e ▸ left_mem_edge P _)⟩
  have hqa := mem_arc_of_notMem h hK hne.1 hne.2
  obtain ⟨hq1, hq2⟩ := hend hne.1 hne.2
  have hqo : q ∈ openTriangle (P (i - 1)) (P i) (P (i + 1)) := by
    by_contra h0
    obtain ⟨h3, h4, h5⟩ := hmiss q hqa hq1 hq2
    rcases mem_segment_of_notMem_openTriangle hc hq h0 with h' | h' | h'
    exacts [h3 h', h4 h', h5 h']
  -- so the whole polygon is in the triangle
  have hall : ∀ p ∈ boundary n P, p ∈ Canon.PlanePolygon.cornerTriangle P i := fun p hp => by
    by_cases h1 : p ∈ edge P (i - 1)
    · exact segment_left_subset_triangle hc (e1 ▸ h1)
    by_cases h2 : p ∈ edge P i
    · exact segment_right_subset_triangle hc (edge_eq_segment P i ▸ h2)
    by_contra h0
    obtain ⟨hp1, hp2⟩ := hend h1 h2
    refine triangleWinding_ne_zero hqo ?_
    rw [← winding_triPolygon]
    refine h.winding_eq_zero_on_arc (Q := triPolygon (P (i - 1)) (P i) (P (i + 1))) (l := 3)
      (by simp [triPolygon]) (b := i + 1) (m := n - 2) (by omega) (fun p hp h1 h2 hm => ?_)
      (mem_arc_of_notMem h hp h1 h2) hp1 (e2 ▸ hp2)
      ((winding_triPolygon p).trans (triangleWinding_eq_zero hc h0)) hqa hq1 (e2 ▸ hq2)
    obtain ⟨h3, h4, h5⟩ := hmiss p hp h1 (e2 ▸ h2)
    obtain ⟨j, ⟨hj0, hj3⟩, hj⟩ := mem_boundary.1 hm
    rw [edge_eq_segment] at hj
    push_cast at hj3
    interval_cases j <;> simp [triPolygon] at hj
    exacts [h3 hj, h4 hj, h5 ((segment_symm ℝ _ _).subset hj)]
  -- and the ray from the middle of the segment away from the vertex misses the polygon
  set m : ℂ := P (i - 1) + ((1 / 2 : ℝ) : ℂ) * (P (i + 1) - P (i - 1)) with hm
  have hm0 : coordV (P (i - 1)) (P i) (P (i + 1)) m = 0 := by
    rw [hm, coordV_combo, (coord_corner_u hc).2.2, (coord_corner_w hc).2.2]
    ring
  have hms : m ∈ Jordan.inside (boundary n P) := hs (by
    rw [openSegment_eq_image']
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp [hm, Complex.real_smul]⟩)
  refine (mem_inside_iff h hms.1).1 hms (winding_eq_zero_of_ray (by simpa using h.periodic 0)
    (e := m - P i) (fun e => ?_) fun t ht hmem => ?_)
  · rw [sub_eq_zero.1 e, coord_corner_v.2.2] at hm0
    exact one_ne_zero hm0
  · rcases ht.eq_or_lt with rfl | ht
    · exact hms.1 (by simpa using hmem)
    have h1 := (hall _ hmem).2.2
    rw [show m + (t : ℂ) * (m - P i) = m + ((-t : ℝ) : ℂ) * (P i - m) by push_cast; ring,
      coordV_combo, hm0, coord_corner_v.2.2] at h1
    linarith

/-- **Ears of simple polygons.** A vertex of a simple closed polygon is an ear in the official sense
exactly when it is one for the proofs: its triangle meets the polygon in the two sides at the vertex
only, and the polygon winds round the points inside the triangle. -/
theorem isEar_iff (h : IsSimple n P) (i : Fin n) :
    Published2.PlanePolygon.IsEar (polygon n P) i ↔ Canon.PlanePolygon.IsEar n P i := by
  have hP : P n = P 0 := by simpa using h.periodic 0
  rw [Published2.PlanePolygon.IsEar, polygon_finRotate_symm h.periodic, polygon_finRotate hP,
    boundary_polygon hP]
  refine ⟨fun hs => ?_, openSegment_subset_inside h⟩
  have hc := cross_ne_zero h hs
  refine ⟨hc, fun q hq hK => triangle_inter h hs hq hK, fun q hq => ?_⟩
  -- the middle of the segment is near the open triangle, which misses the polygon
  set m : ℂ := P (i - 1) + ((1 / 2 : ℝ) : ℂ) * (P (i + 1) - P (i - 1)) with hm
  have hmo : m ∈ openSegment ℝ (P (i - 1)) (P (i + 1)) := by
    rw [openSegment_eq_image']
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp [hm, Complex.real_smul]⟩
  have hmT : m ∈ closure (cornerInside P i) := triangle_subset_closure hc
    (segment_subset_triangle hc
      ((segment_symm ℝ _ _).subset (openSegment_subset_segment ℝ _ _ hmo)))
  have hd : Disjoint (insert m (cornerInside P i)) (boundary n P) := by
    refine disjoint_left.2 ?_
    rintro p (rfl | hp) hpK
    · exact (hs hmo).1 hpK
    · exact cornerInside_disjoint hc hp (triangle_inter h hs (openTriangle_subset hp) hpK)
  have hpre : IsPreconnected (insert m (cornerInside P i)) :=
    isPreconnected_openTriangle.subset_closure (subset_insert _ _)
      (insert_subset hmT subset_closure)
  rw [winding_eq_of_isPreconnected hP hpre hd (mem_insert_of_mem _ hq) (mem_insert _ _)]
  exact (mem_inside_iff h (hs hmo).1).1 (hs hmo)

end Published2.Links.PlanePolygon
