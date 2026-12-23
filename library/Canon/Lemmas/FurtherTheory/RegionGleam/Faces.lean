/-
Faces of simplicial complexes as extreme sets.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Adapted
import Canon.Lemmas.SimplicialComplex.Barycentric
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Faces as extreme sets

The convex hull of a face of a simplex is an extreme set, so what is left of a simplex of a complex
outside a subcomplex is convex.  Each point of a complex has a smallest face that contains it, and
near the point all faces contain that one.

## Main results

* `FurtherTheory.RegionGleam.isExtreme_convexHull`: faces of simplices are extreme.
* `FurtherTheory.RegionGleam.convex_sdiff_space`, `mem_closure_sdiff_space`: simplices outside a
  subcomplex.
* `FurtherTheory.RegionGleam.exists_carrier`: the smallest face at a point.
* `FurtherTheory.RegionGleam.exists_star_nhds`: the faces near a point.
-/

open Set Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

variable {E : Type*}

section Module

variable [AddCommGroup E] [Module ℝ E] {K L : SimplicialComplex ℝ E} {s t : Finset E} {x : E}

/-- A face of a simplex is an extreme set of the simplex. -/
theorem isExtreme_convexHull (ht : AffineIndependent ℝ ((↑) : t → E)) (hst : s ⊆ t) :
    IsExtreme ℝ (convexHull ℝ (t : Set E)) (convexHull ℝ (s : Set E)) := by
  classical
  refine ⟨convexHull_mono (Finset.coe_subset.2 hst), fun x hx y hy z hz hxyz => ?_⟩
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hxyz
  obtain ⟨v, hv, hv1, rfl⟩ := Finset.mem_convexHull'.1 hx
  obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
  obtain ⟨u, -, hu1, hu⟩ := Finset.mem_convexHull'.1 hz
  have key := eq_of_sum_smul_eq ht (w := fun p => a * v p + b * w p)
    (w' := fun p => if p ∈ s then u p else 0) ?_ ?_
  · have h0 : ∀ p ∈ t, p ∉ s → v p = 0 := fun p hp hps => by
      have h := key p hp
      rw [if_neg hps] at h
      nlinarith [mul_nonneg ha.le (hv p hp), mul_nonneg hb.le (hw p hp)]
    refine Finset.mem_convexHull'.2 ⟨v, fun p hp => hv p (hst hp), ?_, ?_⟩
    · rw [Finset.sum_subset hst h0, hv1]
    · exact Finset.sum_subset hst fun p hp hps => by rw [h0 p hp hps, zero_smul]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hv1, hw1, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 hst, hu1]
    linarith
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ite_smul, zero_smul]
    rw [← hu, Finset.sum_ite_mem, Finset.inter_eq_right.2 hst]

/-- The open segment from a point of a simplex to a point of it outside a subcomplex lies outside
the subcomplex. -/
theorem openSegment_subset_sdiff_space (ht : t ∈ K.faces) (hL : L.faces ⊆ K.faces)
    (hx : x ∈ convexHull ℝ (t : Set E)) {y : E} (hy : y ∈ convexHull ℝ (t : Set E) \ L.space) :
    openSegment ℝ x y ⊆ convexHull ℝ (t : Set E) \ L.space := by
  classical
  refine fun z hz => ⟨(convex_convexHull ℝ _).openSegment_subset hx hy.1 hz, fun hzL => ?_⟩
  obtain ⟨r, hr, hzr⟩ := mem_space_iff.1 hzL
  have hzi := K.inter_subset_convexHull ht (hL hr)
    ⟨(convex_convexHull ℝ _).openSegment_subset hx hy.1 hz, hzr⟩
  rw [← Finset.coe_inter] at hzi
  have hyi := (isExtreme_convexHull (K.indep ht) Finset.inter_subset_left).2 hy.1 hx hzi
    (openSegment_symm ℝ x y ▸ hz)
  exact hy.2 (mem_space_iff.2 ⟨r, hr,
    convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_right) hyi⟩)

/-- What a simplex has outside a subcomplex is convex. -/
theorem convex_sdiff_space (ht : t ∈ K.faces) (hL : L.faces ⊆ K.faces) :
    Convex ℝ (convexHull ℝ (t : Set E) \ L.space) :=
  convex_iff_openSegment_subset.2 fun _ hx _ hy => openSegment_subset_sdiff_space ht hL hx.1 hy

/-- Each point of a complex has a smallest face that contains it. -/
theorem exists_carrier (hx : x ∈ K.space) :
    ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧
      ∀ t ∈ K.faces, x ∈ convexHull ℝ (t : Set E) → s ⊆ t := by
  classical
  obtain ⟨s, ⟨hs, hxs⟩, hmin⟩ := WellFounded.has_min (measure (Finset.card (α := E))).wf
    {s | s ∈ K.faces ∧ x ∈ convexHull ℝ (s : Set E)} (mem_space_iff.1 hx)
  refine ⟨s, hs, hxs, fun t ht hxt => ?_⟩
  have hi := K.inter_subset_convexHull hs ht ⟨hxs, hxt⟩
  rw [← Finset.coe_inter] at hi
  have hne : (s ∩ t).Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hi⟩)
  have h := hmin (s ∩ t) ⟨K.down_closed hs Finset.inter_subset_left hne, hi⟩
  exact Finset.inter_eq_left.1
    (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (not_lt.1 h))

end Module

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E} {t : Finset E}
  {x : E}

/-- A simplex outside a subcomplex is the closure of what it has outside the subcomplex. -/
theorem mem_closure_sdiff_space (ht : t ∈ K.faces) (hL : L.faces ⊆ K.faces) (htL : t ∉ L.faces)
    (hx : x ∈ convexHull ℝ (t : Set E)) :
    x ∈ closure (convexHull ℝ (t : Set E) \ L.space) := by
  classical
  have hne := K.nonempty_of_mem_faces ht
  have hc := HandleCalculus.centre_mem_convexHull hne
  refine closure_mono (openSegment_subset_sdiff_space ht hL hx ⟨hc, fun hcL => ?_⟩)
    (segment_subset_closure_openSegment (left_mem_segment ℝ _ _))
  obtain ⟨r, hr, hcr⟩ := mem_space_iff.1 hcL
  have hi := K.inter_subset_convexHull ht (hL hr) ⟨hc, hcr⟩
  rw [← Finset.coe_inter] at hi
  exact htL (L.down_closed hr (Finset.inter_eq_left.1
    (HandleCalculus.eq_of_centre_mem (K.indep ht) hne Finset.inter_subset_left hi)) hne)

/-- Near a point only faces that contain it come up. -/
theorem exists_star_nhds (hK : K.faces.Finite) (x : E) : ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ t ∈ K.faces, (U ∩ convexHull ℝ (t : Set E)).Nonempty → x ∈ convexHull ℝ (t : Set E) := by
  refine ⟨(⋃ t ∈ {t ∈ K.faces | x ∉ convexHull ℝ (t : Set E)}, convexHull ℝ (t : Set E))ᶜ,
    (((hK.subset fun t ht => ht.1).isClosed_biUnion fun t _ =>
      (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed)).isOpen_compl, ?_,
    fun t ht ⟨y, hy, hyt⟩ => ?_⟩
  · simp
  · by_contra h
    exact hy (mem_biUnion (show t ∈ {t ∈ K.faces | x ∉ convexHull ℝ (t : Set E)} from ⟨ht, h⟩) hyt)

end Normed

end FurtherTheory.RegionGleam
