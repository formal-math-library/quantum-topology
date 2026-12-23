/-
The circles of two pigments are the components of the common part of their three surfaces.
-/
import Canon.Lemmas.Checks.FoamSurfaces.Coloured
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmbeddedPolyhedron

/-!
# The circles of two pigments in the polyhedron of a foam

The two monochrome surfaces and the bichrome surface of two pigments of a coloured closed foam are
subspaces of its polyhedron.  Their common part is the union of the bindings at which the pigments
part, and its components are the circles that are counted in the evaluation.

## Main definitions

* `GlFoam.Foam.openEdge`: the inner points of an edge.
* `GlFoam.Colouring.circleSpace`: the common part of the three surfaces of two pigments.

## Main results

* `GlFoam.Colouring.mem_circleSpace_iff`: it is made up of bindings.
* `GlFoam.Colouring.positiveCircleCount_eq_ncard_components`: the number of positive circles is
  that of the components in which all bindings are positive.
-/

open Set GlFoam.Triangulation Checks.FoamSurfaces Checks.TriangleSurface

namespace GlFoam

variable {α : Type} [DecidableEq α]

namespace Foam

variable {F : Foam α} {x : α → ℝ}

/-- The inner points of the edge along which a side lies. -/
def openEdge (F : Foam α) (s : F.Side) : Set (α → ℝ) :=
  openSegment ℝ (Pi.single (tail F.vertex s) 1) (Pi.single (head F.vertex s) 1)

/-- The vertices of the triangles are points of the foam. -/
theorem range_vertex_subset (t : Fin F.numTriangles) : range (F.vertex t) ⊆ points F.vertex := by
  rintro _ ⟨k, rfl⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (t, k))

/-- The coordinates of a point of a triangle add up to one. -/
theorem sum_trianglePoint (t : Fin F.numTriangles) (y : Fin 3 → ℝ) :
    ∑ v ∈ points F.vertex, trianglePoint (F.vertex t) y v = ∑ k, y k := by
  simp only [trianglePoint, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, Finset.sum_eq_single (F.vertex t k)]
  · simp
  · intro v _ hv
    simp [Pi.single_eq_of_ne hv]
  · exact fun h => absurd (range_vertex_subset t ⟨k, rfl⟩) h

/-- A union of triangles lies in the polyhedron. -/
theorem space_subset_polyhedron (A : Finset (Fin F.numTriangles)) : space F A ⊆ F.polyhedron :=
  iUnion₂_subset fun t _ => subset_iUnion_of_subset t subset_rfl

/-- The sides of the triangles lie in the polyhedron. -/
theorem segment_subset_polyhedron (s : F.Side) :
    segment ℝ (Pi.single (tail F.vertex s) 1) (Pi.single (head F.vertex s) 1) ⊆ F.polyhedron :=
  subset_iUnion_of_subset s.1 (segment_subset_convexHull ⟨s.2, rfl⟩ ⟨s.2 + 1, rfl⟩)

/-- The coordinates of a point of the polyhedron. -/
theorem nonneg_and_sum_eq_one (hx : x ∈ F.polyhedron) :
    (∀ v, 0 ≤ x v) ∧ ∑ v ∈ points F.vertex, x v = 1 := by
  obtain ⟨t, hx⟩ := mem_iUnion.1 hx
  obtain ⟨y, hy, rfl⟩ := mem_triangle_iff.1 hx
  refine ⟨fun v => ?_, (sum_trianglePoint t y).trans hy.2⟩
  by_cases hv : v ∈ range (F.vertex t)
  · obtain ⟨k, rfl⟩ := hv
    rw [trianglePoint_vertex (F.vertex_injective t)]
    exact hy.1 k
  · rw [trianglePoint_of_notMem y hv]

/-- A point of the polyhedron does not vanish everywhere. -/
theorem exists_ne_zero (hx : x ∈ F.polyhedron) : ∃ v, x v ≠ 0 := by
  by_contra! h
  simpa [h] using (nonneg_and_sum_eq_one hx).2

/-- A triangle contains a point of the polyhedron if it has all vertices at which the point does not
vanish. -/
theorem mem_space_iff_support (hx : x ∈ F.polyhedron) {A : Finset (Fin F.numTriangles)} :
    x ∈ space F A ↔ ∃ t ∈ A, ∀ v, x v ≠ 0 → v ∈ range (F.vertex t) := by
  rw [mem_space_iff]
  refine exists_congr fun t => and_congr_right fun _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨z, -, rfl⟩ v hv
    by_contra h
    exact hv (trianglePoint_of_notMem z h)
  · have h0 : trianglePoint (F.vertex t) (fun k => x (F.vertex t k)) = x := by
      ext v
      by_cases hv : v ∈ range (F.vertex t)
      · obtain ⟨k, rfl⟩ := hv
        exact trianglePoint_vertex (F.vertex_injective t) _ k
      · rw [trianglePoint_of_notMem _ hv, not_imp_comm.1 (h v) hv]
    refine ⟨_, ⟨fun k => (nonneg_and_sum_eq_one hx).1 _, ?_⟩, h0⟩
    rw [← sum_trianglePoint t, h0, (nonneg_and_sum_eq_one hx).2]

/-- A point of the polyhedron that vanishes off the ends of a side lies on this side. -/
theorem eq_of_support_subset (hx : x ∈ F.polyhedron) {s : F.Side}
    (h : ∀ v, x v ≠ 0 → v ∈ edge F.vertex s) :
    x (tail F.vertex s) + x (head F.vertex s) = 1 ∧
      x (tail F.vertex s) • Pi.single (tail F.vertex s) 1 +
        x (head F.vertex s) • Pi.single (head F.vertex s) 1 = x := by
  have hne := tail_ne_head s
  constructor
  · rw [← (nonneg_and_sum_eq_one hx).2]
    refine (Finset.sum_eq_add_of_mem _ _ (range_vertex_subset s.1 ⟨_, rfl⟩)
      (range_vertex_subset s.1 ⟨_, rfl⟩) hne fun v _ hv => ?_).symm
    by_contra h'
    exact (Sym2.mem_iff.1 (h v h')).elim hv.1 hv.2
  · ext v
    by_cases h1 : v = tail F.vertex s
    · subst h1
      simp [Pi.single_eq_of_ne hne]
    by_cases h2 : v = head F.vertex s
    · subst h2
      simp [Pi.single_eq_of_ne hne.symm]
    · have := not_imp_comm.1 (h v) (by simp [edge, h1, h2])
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, this]

/-- A point of the polyhedron lies on a side if it vanishes off the two ends. -/
theorem mem_segment_iff (hx : x ∈ F.polyhedron) {s : F.Side} :
    x ∈ segment ℝ (Pi.single (tail F.vertex s) 1) (Pi.single (head F.vertex s) 1) ↔
      ∀ v, x v ≠ 0 → v ∈ edge F.vertex s := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨a, b, -, -, -, rfl⟩ v hv
    by_contra h
    rw [edge, Sym2.mem_iff, not_or] at h
    exact hv (by simp [h.1, h.2])
  · obtain ⟨h1, h2⟩ := eq_of_support_subset hx h
    exact ⟨_, _, (nonneg_and_sum_eq_one hx).1 _, (nonneg_and_sum_eq_one hx).1 _, h1, h2⟩

/-- A point of the polyhedron lies inside a side if it does not vanish just at the two ends. -/
theorem mem_openEdge_iff (hx : x ∈ F.polyhedron) {s : F.Side} :
    x ∈ F.openEdge s ↔ ∀ v, x v ≠ 0 ↔ v ∈ edge F.vertex s := by
  refine ⟨fun h v => ⟨(mem_segment_iff hx).1 (openSegment_subset_segment ℝ _ _ h) v, ?_⟩,
    fun h => ?_⟩
  · obtain ⟨a, b, ha, hb, -, rfl⟩ := h
    have hne := tail_ne_head s
    rw [edge, Sym2.mem_iff]
    rintro (rfl | rfl)
    · simp [Pi.single_eq_of_ne hne, ha.ne']
    · simp [Pi.single_eq_of_ne hne.symm, hb.ne']
  · obtain ⟨h1, h2⟩ := eq_of_support_subset hx fun v => (h v).1
    have h0 := (nonneg_and_sum_eq_one hx).1
    exact ⟨_, _, (h0 _).lt_of_ne' ((h _).2 (Sym2.mem_mk_left _ _)),
      (h0 _).lt_of_ne' ((h _).2 (Sym2.mem_mk_right _ _)), h1, h2⟩

/-- A triangle with an inner point of a side has a side along the same edge. -/
theorem exists_side_of_openEdge (hx : x ∈ F.polyhedron) {s : F.Side} (hs : x ∈ F.openEdge s)
    {t : Fin F.numTriangles} (ht : ∀ v, x v ≠ 0 → v ∈ range (F.vertex t)) :
    ∃ r : F.Side, r.1 = t ∧ edge F.vertex r = edge F.vertex s := by
  rw [mem_openEdge_iff hx] at hs
  obtain ⟨a, ha⟩ := ht _ ((hs _).2 (Sym2.mem_mk_left _ _))
  obtain ⟨b, hb⟩ := ht _ ((hs _).2 (Sym2.mem_mk_right _ _))
  have hab : a ≠ b := fun e => tail_ne_head s (by rw [← ha, ← hb, e])
  obtain rfl | rfl : b = a + 1 ∨ a = b + 1 := by omega
  · exact ⟨(t, a), rfl, Sym2.eq_iff.2 (Or.inl ⟨ha, hb⟩)⟩
  · exact ⟨(t, b), rfl, Sym2.eq_iff.2 (Or.inr ⟨hb, ha⟩)⟩

/-- A point in two triangles is a vertex or lies inside a side of the first. -/
theorem eq_single_or_openEdge (hx : x ∈ F.polyhedron) {t t' : Fin F.numTriangles} (hne : t ≠ t')
    (ht : ∀ v, x v ≠ 0 → v ∈ range (F.vertex t)) (ht' : ∀ v, x v ≠ 0 → v ∈ range (F.vertex t')) :
    (∃ v, x = Pi.single v 1) ∨ ∃ s : F.Side, s.1 = t ∧ x ∈ F.openEdge s := by
  obtain ⟨k, hk⟩ : ∃ k, F.vertex t k ∉ range (F.vertex t') := by
    by_contra! h
    refine hne (eq_of_range_eq (Set.eq_of_subset_of_ncard_le ?_ ?_))
    · rintro _ ⟨k, rfl⟩
      exact h k
    · rw [← image_univ, ← image_univ, ncard_image_of_injective _ (F.vertex_injective t),
        ncard_image_of_injective _ (F.vertex_injective t')]
  have hk0 : x (F.vertex t k) = 0 := not_imp_comm.1 (ht' _) hk
  have hsupp : ∀ v, x v ≠ 0 → v = F.vertex t (k + 1) ∨ v = F.vertex t (k + 2) := fun v hv => by
    obtain ⟨l, rfl⟩ := ht v hv
    obtain rfl | rfl | rfl : l = k ∨ l = k + 1 ∨ l = k + 2 := by omega
    exacts [absurd hk0 hv, Or.inl rfl, Or.inr rfl]
  have vertex : ∀ w, (∀ v, x v ≠ 0 → v = w) → x = Pi.single w 1 := fun w hw => by
    have h1 := (nonneg_and_sum_eq_one hx).2
    rw [Finset.sum_eq_single w (fun v _ hv => not_imp_comm.1 (hw v) hv) fun h =>
      not_imp_comm.1 (fun h' => range_vertex_subset t (ht w h')) h] at h1
    ext v
    by_cases hv : v = w
    · rw [hv, h1, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hv, not_imp_comm.1 (hw v) hv]
  by_cases h1 : x (F.vertex t (k + 1)) = 0
  · exact Or.inl ⟨_, vertex _ fun v hv => (hsupp v hv).resolve_left fun h => hv (h ▸ h1)⟩
  by_cases h2 : x (F.vertex t (k + 2)) = 0
  · exact Or.inl ⟨_, vertex _ fun v hv => (hsupp v hv).resolve_right fun h => hv (h ▸ h2)⟩
  refine Or.inr ⟨(t, k + 1), rfl, (mem_openEdge_iff hx).2 fun v => ?_⟩
  rw [edge, Sym2.mem_iff, tail, head, add_assoc]
  refine ⟨hsupp v, ?_⟩
  rintro (rfl | rfl)
  exacts [h1, h2]

end Foam

namespace Colouring

open Foam

variable {N : ℕ} {F : Foam α} (c : Colouring N F) {i j : Fin N} {x : α → ℝ}

/-- Where a triangle with the first pigment only and one with the second meet, there is a circle. -/
theorem exists_circleSide_of_support (hF : F.IsClosed) (hx : x ∈ F.polyhedron)
    {t t' : Fin F.numTriangles} (ht : ∀ v, x v ≠ 0 → v ∈ range (F.vertex t))
    (ht' : ∀ v, x v ≠ 0 → v ∈ range (F.vertex t')) (hi : i ∈ c.pigments t)
    (hj : j ∉ c.pigments t) (hj' : j ∈ c.pigments t') :
    ∃ s, c.IsCircleSide i j s ∧ ∀ v, x v ≠ 0 → v ∈ edge F.vertex s := by
  have hne : t ≠ t' := fun e => hj (e ▸ hj')
  obtain ⟨v, rfl⟩ | ⟨s, rfl, hs⟩ := eq_single_or_openEdge hx hne ht ht'
  · obtain ⟨k, hk⟩ := ht v (by simp)
    obtain ⟨k', hk'⟩ := ht' v (by simp)
    obtain ⟨d, hd, h⟩ : ∃ d, c.IsCircleSide i j d ∧
        (tail F.vertex d = v ∨ head F.vertex d = v) := by
      subst hk
      have h1 : ∀ u, c.indicator i u ≠ 0 → i ∈ c.pigments u := fun u => by simp [indicator]
      by_cases hi' : i ∈ c.pigments t'
      · have := c.exists_circleSide_of_vertex (j := j) hF (c.isUnitCycle_indicator i)
          (fun u => j ∈ c.pigments u) (fun u hu => Or.inl (h1 u hu))
          (fun u u' _ _ hu hu' h => hu' (h.2.1 hu)) (s := (t', k')) (s' := (t, k))
          (by simpa [indicator]) (by simpa [indicator]) hj' hj hk'
        rwa [show tail F.vertex (t', k') = _ from hk'] at this
      · exact c.exists_circleSide_of_vertex (j := j) hF (c.isUnitCycle_sub i j)
          (fun u => i ∈ c.pigments u)
          (fun u hu => by
            by_contra h
            rw [not_or] at h
            simp [indicator, h.1, h.2] at hu)
          (fun u u' _ _ hu hu' h => hu' (h.1.1 hu)) (s := (t, k)) (s' := (t', k'))
          (by simp [indicator, hi, hj]) (by simp [indicator, hi', hj']) hi hi' hk'.symm
    refine ⟨d, hd, fun w hw => ?_⟩
    obtain rfl : w = v := by
      by_contra h'
      exact hw (Pi.single_eq_of_ne h' _)
    exact Sym2.mem_iff.2 (h.imp Eq.symm Eq.symm)
  · obtain ⟨r, rfl, hr⟩ := exists_side_of_openEdge hx hs ht'
    obtain ⟨d, hd, he⟩ := c.exists_circleSide_of_edge hF hr (Or.inl hi) (Or.inr hj')
      fun h => hj (h.2.2 hj')
    exact ⟨d, hd, fun v hv => he ▸ ((mem_openEdge_iff hx).1 hs v).1 hv⟩

variable (i j) in
/-- The common part of the monochrome surfaces and the bichrome surface of two pigments. -/
def circleSpace : Set (α → ℝ) :=
  space F (c.monochrome i) ∩ space F (c.monochrome j) ∩ space F (c.bichrome i j)

/-- The points of the circles are points of the polyhedron. -/
theorem circleSpace_subset : c.circleSpace i j ⊆ F.polyhedron := fun _ hx =>
  space_subset_polyhedron _ hx.1.1

/-- The circles are made up of the circle sides. -/
theorem mem_circleSpace_iff (hF : F.IsClosed) :
    x ∈ c.circleSpace i j ↔ ∃ s, c.IsCircleSide i j s ∧
      x ∈ segment ℝ (Pi.single (tail F.vertex s) 1) (Pi.single (head F.vertex s) 1) := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hx := space_subset_polyhedron _ h1
    rw [mem_space_iff_support hx] at h1 h2 h3
    obtain ⟨t₁, hi, ht₁⟩ := h1
    obtain ⟨t₂, hj, ht₂⟩ := h2
    obtain ⟨t, h, ht⟩ := h3
    simp only [monochrome, bichrome, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj h
    by_cases hi' : i ∈ c.pigments t
    · obtain ⟨s, hs, h'⟩ := c.exists_circleSide_of_support hF hx ht ht₂ hi'
        (fun hj' => h ⟨fun _ => hj', fun _ => hi'⟩) hj
      exact ⟨s, hs, (mem_segment_iff hx).2 h'⟩
    · obtain ⟨s, hs, h'⟩ := c.exists_circleSide_of_support (i := j) (j := i) hF hx ht ht₁
        (by tauto) hi' hi
      exact ⟨s, (c.isCircleSide_swap s).1 hs, (mem_segment_iff hx).2 h'⟩
  · rintro ⟨s, hs, hx'⟩
    have hx := segment_subset_polyhedron s hx'
    have hv := (mem_segment_iff hx).1 hx'
    have key : ∀ r : F.Side, edge F.vertex r = edge F.vertex s →
        ∀ A : Finset (Fin F.numTriangles), r.1 ∈ A → x ∈ space F A := fun r hr A hA =>
      (mem_space_iff_support hx).2 ⟨r.1, hA, fun v h => by
        obtain rfl | rfl := Sym2.mem_iff.1 (hr ▸ hv v h)
        exacts [⟨_, rfl⟩, ⟨_, rfl⟩]⟩
    obtain ⟨a, -, ha, -, ha', -, hs'⟩ := c.mem_parts_of_circleSide hs
    simp only [only, common, Finset.mem_filter, Finset.mem_univ, true_and] at ha' hs'
    refine ⟨⟨key s rfl _ ?_, key s rfl _ ?_⟩, key a ha _ ?_⟩ <;>
      simp [monochrome, bichrome, hs', ha']

/-- A binding with an inner point on a circle belongs to it. -/
theorem isCircleSide_of_openEdge (hF : F.IsClosed) (hx : x ∈ c.circleSpace i j) {s : F.Side}
    (hs : IsThick F.vertex F.prev s) (h : x ∈ F.openEdge s) : c.IsCircleSide i j s := by
  obtain ⟨s', hs', h'⟩ := (c.mem_circleSpace_iff hF).1 hx
  have hx' := c.circleSpace_subset hx
  rw [mem_openEdge_iff hx'] at h
  rw [mem_segment_iff hx'] at h'
  have he : edge F.vertex s' = edge F.vertex s :=
    (Sym2.mem_and_mem_iff (tail_ne_head s)).1 ⟨h' _ ((h _).2 (Sym2.mem_mk_left _ _)),
      h' _ ((h _).2 (Sym2.mem_mk_right _ _))⟩
  obtain rfl := (existsUnique_thick hs.1).unique ⟨hs'.1, he⟩ ⟨hs, rfl⟩
  exact hs'

/-- The ends of the sides through a point of the circles are joined. -/
theorem reachable_of_mem (hF : F.IsClosed) (hx : x ∈ c.circleSpace i j) {v w : α} (hv : x v ≠ 0)
    (hw : x w ≠ 0) : (c.circleGraph i j).Reachable v w := by
  obtain ⟨s, hs, h⟩ := (c.mem_circleSpace_iff hF).1 hx
  rw [mem_segment_iff (segment_subset_polyhedron s h)] at h
  have := (c.circleGraph_adj hs).reachable
  obtain rfl | rfl := Sym2.mem_iff.1 (h v hv) <;> obtain rfl | rfl := Sym2.mem_iff.1 (h w hw)
  exacts [.refl _, this, this.symm, .refl _]

/-- A segment in the circles lies in one component. -/
theorem component_eq_of_segment {x y : c.circleSpace i j}
    (h : segment ℝ (x : α → ℝ) y ⊆ c.circleSpace i j) :
    (x : ConnectedComponents (c.circleSpace i j)) = y := by
  have hp : IsPreconnected ((↑) ⁻¹' segment ℝ (x : α → ℝ) y : Set (c.circleSpace i j)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 h]
    exact (convex_segment _ _).isPreconnected
  exact (ConnectedComponents.coe_eq_coe'.2 (hp.subset_connectedComponent
    (right_mem_segment ℝ (x : α → ℝ) y) (left_mem_segment ℝ (x : α → ℝ) y)))

/-- Joined vertices lie in one component of the circles. -/
theorem component_eq_of_walk (hF : F.IsClosed) {v w : α} (p : (c.circleGraph i j).Walk v w)
    (hv : Pi.single v 1 ∈ c.circleSpace i j) : ∃ hw : Pi.single w 1 ∈ c.circleSpace i j,
      ((⟨_, hv⟩ : c.circleSpace i j) : ConnectedComponents (c.circleSpace i j)) =
        (⟨_, hw⟩ : c.circleSpace i j) := by
  induction p with
  | nil => exact ⟨hv, rfl⟩
  | @cons v u w h p ih =>
    obtain ⟨⟨s, hs, hse⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h
    have hseg : segment ℝ (Pi.single v (1 : ℝ) : α → ℝ) (Pi.single u 1) ⊆ c.circleSpace i j := by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hse
      · exact fun x hx => (c.mem_circleSpace_iff hF).2 ⟨s, hs, hx⟩
      · rw [segment_symm]
        exact fun x hx => (c.mem_circleSpace_iff hF).2 ⟨s, hs, hx⟩
    have hu := hseg (right_mem_segment ℝ _ _)
    obtain ⟨hw, h'⟩ := ih hu
    exact ⟨hw, (c.component_eq_of_segment (x := ⟨_, hv⟩) (y := ⟨_, hu⟩) hseg).trans h'⟩

/-- Points of the circles lie in one component if the vertices near them are joined. -/
theorem component_eq_iff (hF : F.IsClosed) {x y : c.circleSpace i j} {v w : α} (hv : x.1 v ≠ 0)
    (hw : y.1 w ≠ 0) : (x : ConnectedComponents (c.circleSpace i j)) = y ↔
      (c.circleGraph i j).Reachable v w := by
  constructor
  · intro h
    have hopen : ∀ P : α → Prop, IsOpen {z : c.circleSpace i j | ∃ u, z.1 u ≠ 0 ∧ P u} := by
      intro P
      convert isOpen_iUnion fun u => (isOpen_ne_fun ((continuous_apply u).comp
        continuous_subtype_val) (continuous_const (y := (0 : ℝ)))).and (isOpen_const (p := P u))
      using 1
      ext z
      simp
    have hS : IsClopen {z : c.circleSpace i j | ∃ u, z.1 u ≠ 0 ∧
        (c.circleGraph i j).Reachable v u} := by
      refine ⟨⟨?_⟩, hopen _⟩
      convert hopen fun u => ¬ (c.circleGraph i j).Reachable v u using 1
      ext z
      obtain ⟨u, hu⟩ := exists_ne_zero (c.circleSpace_subset z.2)
      refine ⟨fun h => ⟨u, hu, fun h' => h ⟨u, hu, h'⟩⟩, ?_⟩
      rintro ⟨u, hu, h'⟩ ⟨u', hu', h''⟩
      exact h' (h''.trans (c.reachable_of_mem hF z.2 hu' hu))
    obtain ⟨u, hu, h'⟩ := hS.connectedComponent_subset ⟨v, hv, .refl _⟩
      (ConnectedComponents.coe_eq_coe'.1 h.symm)
    exact h'.trans (c.reachable_of_mem hF y.2 hu hw)
  · rintro ⟨p⟩
    have key : ∀ (x : c.circleSpace i j) v, x.1 v ≠ 0 → ∃ hv : Pi.single v 1 ∈ c.circleSpace i j,
        (x : ConnectedComponents (c.circleSpace i j)) = (⟨_, hv⟩ : c.circleSpace i j) := by
      intro x v hv
      obtain ⟨s, hs, h⟩ := (c.mem_circleSpace_iff hF).1 x.2
      have hsub : segment ℝ (x : α → ℝ) (Pi.single v 1) ⊆ c.circleSpace i j := by
        refine fun z hz => (c.mem_circleSpace_iff hF).2 ⟨s, hs, ?_⟩
        refine (convex_segment _ _).segment_subset h ?_ hz
        obtain rfl | rfl := Sym2.mem_iff.1
          ((mem_segment_iff (segment_subset_polyhedron s h)).1 h v hv)
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      exact ⟨hsub (right_mem_segment ℝ _ _), c.component_eq_of_segment (y := ⟨_, _⟩) hsub⟩
    obtain ⟨hv, h1⟩ := key x v hv
    obtain ⟨hw, h2⟩ := key y w hw
    obtain ⟨_, h3⟩ := c.component_eq_of_walk hF p hv
    exact h1.trans (h3.trans h2.symm)

/-- **Positive circles in the polyhedron.** -/
theorem positiveCircleCount_eq_ncard_components (hF : F.IsClosed) : c.positiveCircleCount i j =
    {C : ConnectedComponents (c.circleSpace i j) | ∀ x : c.circleSpace i j, x = C →
      ∀ s, IsThick F.vertex F.prev s → x.1 ∈ F.openEdge s → c.IsPositiveSide i j s}.ncard := by
  have hmem : ∀ s, c.IsCircleSide i j s → Pi.single (tail F.vertex s) 1 ∈ c.circleSpace i j :=
    fun s hs => (c.mem_circleSpace_iff hF).2 ⟨s, hs, left_mem_segment ℝ _ _⟩
  have hone : ∀ v : α, (Pi.single v 1 : α → ℝ) v ≠ 0 := fun v => by simp
  refine ncard_congr (fun C hC => ((⟨_, hmem _ hC.1.choose_spec.1⟩ : c.circleSpace i j) :
    ConnectedComponents (c.circleSpace i j))) (fun C hC x hx s hs h => ?_)
    (fun C C' hC hC' h => ?_) fun K hK => ?_
  · refine hC.2 s (c.isCircleSide_of_openEdge hF x.2 hs h) ?_
    rw [← hC.1.choose_spec.2, SimpleGraph.ConnectedComponent.eq]
    exact (c.component_eq_iff hF (((mem_openEdge_iff (c.circleSpace_subset x.2)).1 h _).2
      (Sym2.mem_mk_left _ _)) (hone _)).1 hx
  · rw [← hC.1.choose_spec.2, ← hC'.1.choose_spec.2, SimpleGraph.ConnectedComponent.eq]
    exact (c.component_eq_iff hF (hone _) (hone _)).1 h
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨v, hv⟩ := exists_ne_zero (c.circleSpace_subset x.2)
    obtain ⟨s, hs, hx⟩ := (c.mem_circleSpace_iff hF).1 x.2
    have hvs : (c.circleGraph i j).Reachable (tail F.vertex s) v := by
      obtain rfl | rfl := Sym2.mem_iff.1
        ((mem_segment_iff (c.circleSpace_subset x.2)).1 hx v hv)
      exacts [.refl _, (c.circleGraph_adj hs).reachable]
    have hC : (∃ r, c.IsCircleSide i j r ∧ (c.circleGraph i j).connectedComponentMk
        (tail F.vertex r) = (c.circleGraph i j).connectedComponentMk v) :=
      ⟨s, hs, SimpleGraph.ConnectedComponent.sound hvs⟩
    refine ⟨_, ⟨hC, fun s' hs' h => ?_⟩, ?_⟩
    · obtain ⟨y, hy⟩ : (F.openEdge s').Nonempty :=
        ⟨_, 2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
      have hy' := (c.mem_circleSpace_iff hF).2 ⟨s', hs', openSegment_subset_segment ℝ _ _ hy⟩
      refine hK ⟨y, hy'⟩ ((c.component_eq_iff hF (((mem_openEdge_iff
        (c.circleSpace_subset hy')).1 hy _).2 (Sym2.mem_mk_left _ _)) hv).2 ?_) s' hs'.1 hy
      exact SimpleGraph.ConnectedComponent.eq.1 h
    · refine (c.component_eq_iff hF (hone _) hv).2 ?_
      exact SimpleGraph.ConnectedComponent.eq.1 hC.choose_spec.2

end Colouring

end GlFoam
