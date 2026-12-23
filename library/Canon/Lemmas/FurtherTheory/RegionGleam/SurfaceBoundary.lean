/-
A combinatorial surface next to its boundary.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.Dimension
import Canon.Lemmas.FurtherTheory.RegionGleam.Faces
import Canon.Lemmas.FurtherTheory.SurfaceLinks
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# A surface next to a boundary point

At a boundary point of a combinatorial surface with boundary the interior comes arbitrarily close
and is connected in arbitrarily small neighbourhoods: what the triangles at the point have off the
boundary is convex, and at a vertex consecutive triangles have an edge in common.

## Main results

* `FurtherTheory.RegionGleam.exists_triangle`: each face lies in a triangle.
* `FurtherTheory.RegionGleam.mem_closure_interior`: the interior is dense at the boundary.
* `FurtherTheory.RegionGleam.exists_nhds_isPreconnected_interior`: small connected interiors.
-/

open Set Topology Relation Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : SimplicialComplex ℝ E} {y : E}

/-- A triangle is no boundary face. -/
theorem notMem_boundary_of_card {t : Finset E} (ht : t.card = 3) : t ∉ (C.boundary 2).faces :=
  fun ⟨_, _, _, htu, hu, _⟩ => absurd (Finset.card_le_card htu) (by omega)

/-- A boundary edge lies in one triangle only. -/
theorem eq_of_mem_boundary {e s t : Finset E} (he : e ∈ (C.boundary 2).faces) (he2 : e.card = 2)
    (hs : s ∈ C.faces ∧ e ⊆ s ∧ s.card = 3) (ht : t ∈ C.faces ∧ e ⊆ t ∧ t.card = 3) : s = t := by
  obtain ⟨-, r, -, her, hr2, w, -, huniq⟩ := he
  obtain rfl := Finset.eq_of_subset_of_card_le her (by omega)
  exact (huniq s hs).trans (huniq t ht).symm

variable [DecidableEq E]

/-- Each face of a surface with boundary lies in a triangle. -/
theorem exists_triangle (hC : C.IsCombinatorialManifoldWithBoundary 2) {s : Finset E}
    (hs : s ∈ C.faces) : ∃ t ∈ C.faces, s ⊆ t ∧ t.card = 3 := by
  have hedge : ∀ {v w : E}, v ≠ w → {v, w} ∈ C.faces → ∃ t ∈ C.faces, {v, w} ⊆ t ∧ t.card = 3 := by
    intro v w hvw he
    obtain ⟨t, ht, h3, hv, hw⟩ : {t | t ∈ C.faces ∧ t.card = 3 ∧ v ∈ t ∧ w ∈ t}.Nonempty :=
      nonempty_of_ncard_ne_zero (by
        rcases SurfaceLinks.ncard_triangles hC hvw he with h | h <;> omega)
    exact ⟨t, ht, by simp [Finset.insert_subset_iff, hv, hw], h3⟩
  have hle := card_le_of_isCombinatorialManifoldWithBoundary hC hs
  have hpos := (C.nonempty_of_mem_faces hs).card_pos
  obtain h1 | h2 | h3 : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
    obtain ⟨-, ⟨x, hx, -⟩, -⟩ := SurfaceLinks.space_link hC hs
    obtain ⟨r, hr, -⟩ := mem_space_iff.1 hx
    obtain ⟨w, hw⟩ := (C.link {v}).nonempty_of_mem_faces hr
    obtain ⟨hvw, he⟩ := SurfaceLinks.singleton_mem_link.1 ((C.link {v}).down_closed hr
      (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w))
    obtain ⟨t, ht, hst, h3⟩ := hedge hvw he
    exact ⟨t, ht, (by simp : {v} ⊆ ({v, w} : Finset E)).trans hst, h3⟩
  · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.1 h2
    exact hedge hvw hs
  · exact ⟨s, hs, subset_rfl, h3⟩

/-- A boundary point is a limit of interior points. -/
theorem mem_closure_interior (hC : C.IsCombinatorialManifoldWithBoundary 2)
    (hy : y ∈ (C.boundary 2).space) : y ∈ closure (C.space \ (C.boundary 2).space) := by
  obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
  obtain ⟨t, ht, hst, h3⟩ := exists_triangle hC hs.1
  exact closure_mono (sdiff_subset_sdiff_left (C.convexHull_subset_space ht))
    (mem_closure_sdiff_space ht (fun _ h => h.1) (notMem_boundary_of_card h3)
      (convexHull_mono (Finset.coe_subset.2 hst) hys))

/-- A boundary point has arbitrarily small open neighbourhoods whose interior parts are
connected. -/
theorem exists_nhds_isPreconnected_interior (hC : C.IsCombinatorialManifoldWithBoundary 2)
    (hy : y ∈ (C.boundary 2).space) {O : Set E} (hO : O ∈ 𝓝 y) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ U ⊆ O ∧
      IsPreconnected ((C.space \ (C.boundary 2).space) ∩ U) := by
  obtain ⟨V, hV, hyV, hstar⟩ := exists_star_nhds hC.1 y
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hO (hV.mem_nhds hyV))
  refine ⟨Metric.ball y ε, Metric.isOpen_ball, Metric.mem_ball_self hε,
    hball.trans inter_subset_left, ?_⟩
  set B := (C.boundary 2).space
  have hB : (C.boundary 2).faces ⊆ C.faces := fun _ h => h.1
  set P : Finset E → Set E := fun t => (convexHull ℝ (t : Set E) \ B) ∩ Metric.ball y ε
  set T := {t | t ∈ C.faces ∧ t.card = 3 ∧ y ∈ convexHull ℝ (t : Set E)}
  -- a common face of two triangles that is off the boundary gives common points
  have hmeet : ∀ {e s t : Finset E}, e ∈ C.faces → e ∉ (C.boundary 2).faces →
      y ∈ convexHull ℝ (e : Set E) → e ⊆ s → e ⊆ t → (P s ∩ P t).Nonempty := by
    intro e s t he heB hye hes het
    obtain ⟨z, hz, hze⟩ := mem_closure_iff.1 (mem_closure_sdiff_space he hB heB hye) _
      Metric.isOpen_ball (Metric.mem_ball_self hε)
    exact ⟨z, ⟨⟨convexHull_mono (Finset.coe_subset.2 hes) hze.1, hze.2⟩, hz⟩,
      ⟨convexHull_mono (Finset.coe_subset.2 het) hze.1, hze.2⟩, hz⟩
  have heq : (C.space \ B) ∩ Metric.ball y ε = ⋃ t ∈ T, P t := by
    ext x
    constructor
    · rintro ⟨⟨hx, hxB⟩, hxU⟩
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
      obtain ⟨t, ht, hst, h3⟩ := exists_triangle hC hs
      have hxt := convexHull_mono (Finset.coe_subset.2 hst) hxs
      exact mem_biUnion (show t ∈ T from ⟨ht, h3, hstar t ht ⟨x, (hball hxU).2, hxt⟩⟩)
        ⟨⟨hxt, hxB⟩, hxU⟩
    · intro hx
      obtain ⟨t, ht, ⟨hxt, hxB⟩, hxU⟩ := mem_iUnion₂.1 hx
      exact ⟨⟨C.convexHull_subset_space ht.1 hxt, hxB⟩, hxU⟩
  rw [heq]
  refine IsPreconnected.biUnion_of_reflTransGen (fun t ht =>
    ((convex_sdiff_space ht.1 hB).inter (convex_ball y ε)).isPreconnected)
    fun s hs t ht => ?_
  obtain ⟨r, hr, hyr⟩ := mem_space_iff.1 hy
  obtain ⟨σ, hσ, hyσ, hmin⟩ := exists_carrier (C.convexHull_subset_space hr.1 hyr)
  have hσB := (C.boundary 2).down_closed hr (hmin r hr.1 hyr) (C.nonempty_of_mem_faces hσ)
  obtain h1 | h2 : σ.card = 1 ∨ σ.card = 2 := by
    obtain ⟨-, e, -, hσe, he2, -⟩ := hσB
    have := Finset.card_le_card hσe
    have := (C.nonempty_of_mem_faces hσ).card_pos
    omega
  · -- a vertex
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
    obtain rfl : y = v := by simpa using hyσ
    have hT : ∀ {t}, t ∈ T ↔ t ∈ C.faces ∧ t.card = 3 ∧ y ∈ t := fun {t} =>
      and_congr_right fun ht => and_congr_right fun _ =>
        ⟨fun h => Finset.singleton_subset_iff.1 (hmin t ht h), fun h => subset_convexHull ℝ _ h⟩
    refine ReflTransGen.mono (fun a b hab => ?_) _ _
      (SurfaceLinks.reflTransGen_triangles hC (hT.1 hs) (hT.1 ht))
    obtain ⟨ha, hb, w, hyw, hwa, hwb⟩ := hab
    have hea : {y, w} ⊆ a := by simp [Finset.insert_subset_iff, ha.2.2, hwa]
    have heb : {y, w} ⊆ b := by simp [Finset.insert_subset_iff, hb.2.2, hwb]
    refine ⟨?_, hT.2 ha⟩
    by_cases heB : {y, w} ∈ (C.boundary 2).faces
    · obtain rfl := eq_of_mem_boundary heB (Finset.card_pair hyw) ⟨ha.1, hea, ha.2.1⟩
        ⟨hb.1, heb, hb.2.1⟩
      exact hmeet ha.1 (notMem_boundary_of_card ha.2.1) (subset_convexHull ℝ _ ha.2.2) subset_rfl
        subset_rfl
    · exact hmeet (C.down_closed ha.1 hea (by simp)) heB (subset_convexHull ℝ _ (by simp)) hea heb
  · -- an inner point of an edge
    obtain rfl := eq_of_mem_boundary hσB h2 ⟨hs.1, hmin s hs.1 hs.2.2, hs.2.1⟩
      ⟨ht.1, hmin t ht.1 ht.2.2, ht.2.1⟩
    exact .refl

end FurtherTheory.RegionGleam
