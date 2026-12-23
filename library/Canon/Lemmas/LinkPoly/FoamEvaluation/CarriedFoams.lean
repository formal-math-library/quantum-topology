/-
Homeomorphisms of space that take one foam to another.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BindingPages
import Canon.Lemmas.LinkPoly.FoamEvaluation.TopologicalValue

/-!
# Foams taken to each other by a homeomorphism of space

A homeomorphism of space carries one foam in space to another if it takes the facets onto facets of
the same thickness and their positive sides to positive sides.  The triangles need not correspond.
An ambient isotopy of foams ends in such a homeomorphism.  The facets at a binding then correspond
in their cyclic orders, as these follow the left-hand rule in both foams, so that closed foams of
this kind have the same evaluation: **isotopic foams evaluate equally**.

## Main definitions

* `GlFoam.openTriangle`: the inner points of a triangle.
* `GlFoam.Foam.region`: the part of space that a facet fills.
* `GlFoam.Foam.IsCarriedTo`, `GlFoam.DecoratedFoam.IsCarriedTo`: a homeomorphism of space carries a
  foam to another one.

## Main results

* `GlFoam.Foam.IsCarriedTo.exists_homeo`: such foams are homeomorphic, with their cyclic orders.
* `GlFoam.DecoratedFoam.IsCarriedTo.evaluation_eq`: they have the same evaluation.
-/

open Set Filter Topology GlFoam.Triangulation Checks.FoamSurfaces Checks.TriangleSurface

namespace GlFoam

section Triangle

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {q : Fin 3 → E} {z : E}

private theorem sum_side {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (k : Fin 3) :
    ∑ j, f j = f k + f (k + 1) + f (k + 2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft k) f, Fin.sum_univ_three]
  simp

/-- The points of a triangle. -/
private theorem mem_convexHull_iff : z ∈ convexHull ℝ (range q) ↔
    ∃ y ∈ stdSimplex ℝ (Fin 3), ∑ k, y k • q k = z := by
  have h : range q =
      Fintype.linearCombination ℝ q '' range fun i j => if i = j then (1 : ℝ) else 0 := by
    rw [← range_comp]
    congr 1
    ext i
    simp [Fintype.linearCombination_apply]
  rw [h, ← LinearMap.image_convexHull, convexHull_basis_eq_stdSimplex]
  simp [Fintype.linearCombination_apply]

/-- The inner points of a triangle. -/
def openTriangle (q : Fin 3 → E) : Set E :=
  {z | ∃ y : Fin 3 → ℝ, (∀ k, 0 < y k) ∧ ∑ k, y k = 1 ∧ ∑ k, y k • q k = z}

/-- The inner points of a triangle are points of it. -/
private theorem openTriangle_subset : openTriangle q ⊆ convexHull ℝ (range q) := by
  rintro _ ⟨y, hy, h1, rfl⟩
  exact mem_convexHull_iff.2 ⟨y, ⟨fun k => (hy k).le, h1⟩, rfl⟩

end Triangle

/-- Near an inner point of an edge a triangle is a half-plane. -/
private theorem eventually_mem_of_page {q : Fin 3 → (ℝ × ℝ) × ℝ} {k : Fin 3} {x w : (ℝ × ℝ) × ℝ}
    (hx : x ∈ openSegment ℝ (q k) (q (k + 1)))
    (hw : det3 (q (k + 1) - q k) (q (k + 2) - q k) w ≠ 0) :
    ∀ᶠ z in 𝓝 x,
      (z - x ∈ page (q (k + 1) - q k) (q (k + 2) - q k) → z ∈ convexHull ℝ (range q)) ∧
        (z - x ∈ innerPage (q (k + 1) - q k) (q (k + 2) - q k) → z ∈ openTriangle q) := by
  obtain ⟨p, r, hp, hr, hpr, hx⟩ := hx
  generalize hd : q (k + 1) - q k = d at *
  generalize hu : q (k + 2) - q k = u at *
  have hc {f g : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun z => det3 (f z) (g z) w / det3 d u w := by
    unfold det3
    fun_prop
  have h1 := (hc (f := fun z => z - x) (by fun_prop) (continuous_const (y := u))).tendsto x
  have h2 := (hc (continuous_const (y := d)) (g := fun z => z - x) (by fun_prop)).tendsto x
  have h0 : det3 0 u w = 0 ∧ det3 d 0 w = 0 := by simp [det3]
  simp only [sub_self, h0.1, h0.2, zero_div] at h1 h2
  filter_upwards [h1.eventually_const_lt (show -r < 0 by linarith),
    (h1.add h2).eventually_lt_const (show 0 + 0 < p by linarith)] with z hz hz'
  suffices key : ∀ a t : ℝ, z - x = a • u + t • d → ∃ y : Fin 3 → ℝ,
      (∀ j, j = k + 2 ∨ 0 < y j) ∧ y (k + 2) = a ∧ ∑ j, y j = 1 ∧ ∑ j, y j • q j = z by
    constructor
    · rintro ⟨a, t, ha, h⟩
      obtain ⟨y, h1, h2, h3, h4⟩ := key a t h
      refine mem_convexHull_iff.2 ⟨y, ⟨fun j => ?_, h3⟩, h4⟩
      obtain rfl | h := h1 j
      exacts [h2 ▸ ha, h.le]
    · rintro ⟨a, t, ha, h⟩
      obtain ⟨y, h1, h2, h3, h4⟩ := key a t h
      refine ⟨y, fun j => ?_, h3, h4⟩
      obtain rfl | h := h1 j
      exacts [h2 ▸ ha, h]
  intro a t hat
  have ha : det3 d (z - x) w / det3 d u w = a := by
    rw [hat, div_eq_iff hw]
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have ht : det3 (z - x) u w / det3 d u w = t := by
    rw [hat, div_eq_iff hw]
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [ht] at hz hz'
  rw [ha] at hz'
  have h3 : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by omega
  refine ⟨fun j => if j = k then p - t - a else if j = k + 1 then r + t else a, fun j => ?_, ?_, ?_,
    ?_⟩
  · by_cases h4 : j = k
    · exact .inr (by simp only [h4, if_true]; linarith)
    by_cases h5 : j = k + 1
    · exact .inr (by simp only [h5, h3.1, if_true, if_false]; linarith)
    · exact .inl (by omega)
  · simp [h3.2.1, h3.2.2]
  · rw [sum_side _ k]
    simp only [h3.1, h3.2.1, h3.2.2, if_true, if_false]
    linarith
  · rw [sum_side _ k]
    simp only [h3.1, h3.2.1, h3.2.2, if_true, if_false]
    rw [← sub_add_cancel z x, hat, ← hx, ← hd, ← hu]
    module

/-- Seen from a point of an edge a triangle lies in a half-plane. -/
private theorem sub_mem_page {q : Fin 3 → (ℝ × ℝ) × ℝ} {k : Fin 3} {x z : (ℝ × ℝ) × ℝ}
    (hx : x ∈ openSegment ℝ (q k) (q (k + 1))) (hz : z ∈ convexHull ℝ (range q)) :
    z - x ∈ page (q (k + 1) - q k) (q (k + 2) - q k) := by
  obtain ⟨p, r, -, -, hpr, rfl⟩ := hx
  obtain ⟨y, ⟨hy, h1⟩, rfl⟩ := mem_convexHull_iff.1 hz
  refine ⟨y (k + 2), y (k + 1) - r, hy _, ?_⟩
  rw [sum_side _ k] at h1 ⊢
  rw [show y k = 1 - y (k + 1) - y (k + 2) by linarith, show p = 1 - r by linarith]
  module

private theorem page_neg_sub (d u : (ℝ × ℝ) × ℝ) : page (-d) (u - d) = page d u := by
  ext z
  constructor
  · rintro ⟨a, t, ha, rfl⟩
    exact ⟨a, -a - t, ha, by module⟩
  · rintro ⟨a, t, ha, rfl⟩
    exact ⟨a, -a - t, ha, by module⟩

private theorem innerPage_neg_sub (d u : (ℝ × ℝ) × ℝ) : innerPage (-d) (u - d) = innerPage d u := by
  ext z
  constructor
  · rintro ⟨a, t, ha, rfl⟩
    exact ⟨a, -a - t, ha, by module⟩
  · rintro ⟨a, t, ha, rfl⟩
    exact ⟨a, -a - t, ha, by module⟩

/-- The positive side of a triangle does not depend on where its corners begin. -/
private theorem det3_triangle (q : Fin 3 → (ℝ × ℝ) × ℝ) (k : Fin 3) (v : (ℝ × ℝ) × ℝ) :
    det3 (q (k + 1) - q k) (q (k + 2) - q k) v = det3 (q 1 - q 0) (q 2 - q 0) v := by
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · rfl
  all_goals
    simp only [det3, Fin.reduceAdd, Prod.fst_sub, Prod.snd_sub]
    ring

namespace Foam

variable {F G : Foam ((ℝ × ℝ) × ℝ)}

/-- The part of space that a facet fills. -/
def region (F : Foam ((ℝ × ℝ) × ℝ)) (f : Facet F.vertex) : Set ((ℝ × ℝ) × ℝ) :=
  ⋃ (t) (_ : F.facet t = f), convexHull ℝ (range (F.vertex t))

/-- The points of a facet lie in its triangles. -/
theorem mem_region_iff {f : Facet F.vertex} {z : (ℝ × ℝ) × ℝ} :
    z ∈ F.region f ↔ ∃ t, F.facet t = f ∧ z ∈ convexHull ℝ (range (F.vertex t)) := by
  simp [region]

/-- The place of a point of a triangle. -/
private theorem placement_trianglePoint {x : F.polyhedron} {t : Fin F.numTriangles} {y : Fin 3 → ℝ}
    (h : trianglePoint (F.vertex t) y = x) : F.placement id x = ∑ k, y k • F.vertex t k := by
  simp only [placement, ← h, trianglePoint, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, id,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (F.vertex t k)]
  · simp
  · intro v _ hv
    simp [Pi.single_eq_of_ne hv]
  · exact fun h => absurd (range_vertex_subset t ⟨k, rfl⟩) h

/-- A point of a triangle in space comes from a point of the polyhedron. -/
private theorem exists_point {t : Fin F.numTriangles} {z : (ℝ × ℝ) × ℝ} {y : Fin 3 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 3)) (hz : ∑ k, y k • F.vertex t k = z) :
    ∃ x : F.polyhedron, trianglePoint (F.vertex t) y = x ∧ F.placement id x = z :=
  ⟨⟨trianglePoint (F.vertex t) y, mem_iUnion.2 ⟨t, mem_triangle_iff.2 ⟨y, hy, rfl⟩⟩⟩, rfl,
    (placement_trianglePoint rfl).trans hz⟩

/-- A point of the polyhedron lies in a triangle in space if it does so in the polyhedron. -/
theorem placement_mem_iff (hF : F.IsEmbedded id) (x : F.polyhedron) (t : Fin F.numTriangles) :
    F.placement id x ∈ convexHull ℝ (range (F.vertex t)) ↔
      ∀ v, x.1 v ≠ 0 → v ∈ range (F.vertex t) := by
  have h0 := mem_space_iff_support x.2 (A := {t})
  simp only [space, Finset.mem_singleton, iUnion_iUnion_eq_left, exists_eq_left] at h0
  rw [← h0, mem_convexHull_iff, mem_triangle_iff]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨x', hx', h'⟩ := exists_point hy h
    rw [← ((F.isEmbedded_iff_isEmbedding id).1 hF).1.injective h']
    exact ⟨y, hy, hx'⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, (placement_trianglePoint h).symm⟩

/-- A point of the polyhedron lies in a facet in space if it does so in the polyhedron. -/
private theorem placement_mem_region_iff (hF : F.IsEmbedded id) (x : F.polyhedron)
    (f : Facet F.vertex) : F.placement id x ∈ F.region f ↔ x.1 ∈ F.facetSpace f := by
  simp only [mem_region_iff, placement_mem_iff hF, mem_facetSpace_iff x.2]

/-- The foam in space is made up of its facets. -/
private theorem range_placement : range (F.placement id) = ⋃ f, F.region f := by
  ext z
  simp only [mem_range, mem_iUnion, mem_region_iff]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨t, ht⟩ := mem_iUnion.1 x.2
    obtain ⟨y, hy, h⟩ := mem_triangle_iff.1 ht
    exact ⟨_, t, rfl, mem_convexHull_iff.2 ⟨y, hy, (placement_trianglePoint h).symm⟩⟩
  · rintro ⟨_, t, -, ht⟩
    obtain ⟨y, hy, h⟩ := mem_convexHull_iff.1 ht
    obtain ⟨x, -, hx⟩ := exists_point hy h
    exact ⟨x, hx⟩

/-- An inner point of a triangle lies in no other triangle. -/
private theorem eq_of_mem_openTriangle (hF : F.IsEmbedded id) {t t' : Fin F.numTriangles}
    {z : (ℝ × ℝ) × ℝ} (hz : z ∈ openTriangle (F.vertex t))
    (hz' : z ∈ convexHull ℝ (range (F.vertex t'))) : t = t' := by
  obtain ⟨y, hy, h1, h⟩ := hz
  obtain ⟨x, hx, rfl⟩ := exists_point ⟨fun k => (hy k).le, h1⟩ h
  rw [placement_mem_iff hF] at hz'
  refine eq_of_range_eq (Set.eq_of_subset_of_ncard_le ?_ ?_)
  · rintro _ ⟨k, rfl⟩
    refine hz' _ ?_
    rw [← hx, trianglePoint_vertex (F.vertex_injective t)]
    exact (hy k).ne'
  · rw [← image_univ, ← image_univ, ncard_image_of_injective _ (F.vertex_injective t),
      ncard_image_of_injective _ (F.vertex_injective t')]

/-- An inner point of an edge in space. -/
theorem placement_mem_openSegment {s : F.Side} {x : F.polyhedron} (hx : x.1 ∈ F.openEdge s) :
    F.placement id x ∈ openSegment ℝ (tail F.vertex s) (head F.vertex s) := by
  obtain ⟨a, b, ha, hb, hab, h⟩ := hx
  have h3 : s.2 + 1 ≠ s.2 ∧ s.2 + 2 ≠ s.2 ∧ s.2 + 2 ≠ s.2 + 1 := by omega
  refine ⟨a, b, ha, hb, hab, ?_⟩
  rw [placement_trianglePoint (t := s.1)
    (y := fun j => if j = s.2 then a else if j = s.2 + 1 then b else 0), sum_side _ s.2]
  · simp [h3, tail, head]
  · rw [← h, trianglePoint, sum_side _ s.2]
    simp [h3, tail, head]

/-- The direction of the binding along the thick side `s`, that of the thin sides. -/
private def axis (s : F.Side) : (ℝ × ℝ) × ℝ := tail F.vertex s - head F.vertex s

/-- The direction in which the triangle with the side `r` lies at the binding along `s`. -/
private def wing (s r : F.Side) : (ℝ × ℝ) × ℝ := F.vertex r.1 (r.2 + 2) - head F.vertex s

/-- The direction of a triangle at one of its sides. -/
private theorem axis_wing {s r : F.Side} (h : edge F.vertex r = edge F.vertex s) :
    (axis s = F.vertex r.1 (r.2 + 1) - F.vertex r.1 r.2 ∧
      wing s r = F.vertex r.1 (r.2 + 2) - F.vertex r.1 r.2) ∨
    (axis s = -(F.vertex r.1 (r.2 + 1) - F.vertex r.1 r.2) ∧
      wing s r = F.vertex r.1 (r.2 + 2) - F.vertex r.1 r.2 -
        (F.vertex r.1 (r.2 + 1) - F.vertex r.1 r.2)) := by
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := ends_of_edge_eq h
  · refine .inr ⟨?_, ?_⟩
    · rw [axis, ← h1, ← h2, tail, head]
      abel
    · rw [wing, ← h2, head]
      abel
  · exact .inl ⟨by rw [axis, ← h1, ← h2, tail, head], by rw [wing, ← h1, tail]⟩

/-- Near an inner point of a binding the triangles along it are half-planes. -/
private theorem eventually_mem_of_wing {s r : F.Side} (hr : edge F.vertex r = edge F.vertex s)
    {x w : (ℝ × ℝ) × ℝ} (hx : x ∈ openSegment ℝ (tail F.vertex s) (head F.vertex s))
    (hw : det3 (axis s) (wing s r) w ≠ 0) :
    ∀ᶠ z in 𝓝 x, (z - x ∈ page (axis s) (wing s r) ↔ z ∈ convexHull ℝ (range (F.vertex r.1))) ∧
      (z - x ∈ innerPage (axis s) (wing s r) → z ∈ openTriangle (F.vertex r.1)) := by
  have hx' : x ∈ openSegment ℝ (F.vertex r.1 r.2) (F.vertex r.1 (r.2 + 1)) := by
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := ends_of_edge_eq hr
    · rwa [← h1, ← h2] at hx
    · rwa [← h1, ← h2, openSegment_symm] at hx
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := axis_wing hr
  · rw [h1, h2] at hw ⊢
    filter_upwards [eventually_mem_of_page hx' hw] with z hz
    exact ⟨⟨hz.1, sub_mem_page hx'⟩, hz.2⟩
  · rw [h1, h2] at hw ⊢
    rw [page_neg_sub, innerPage_neg_sub]
    have hw' : det3 (F.vertex r.1 (r.2 + 1) - F.vertex r.1 r.2)
        (F.vertex r.1 (r.2 + 2) - F.vertex r.1 r.2) w ≠ 0 := fun h => hw <| by
      rw [← neg_eq_zero, ← h]
      simp only [det3, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]
      ring
    filter_upwards [eventually_mem_of_page hx' hw'] with z hz
    exact ⟨⟨hz.1, sub_mem_page hx'⟩, hz.2⟩

/-- The triangles near a point are those that contain it. -/
private theorem eventually_mem_of_mem (x : (ℝ × ℝ) × ℝ) :
    ∀ᶠ z in 𝓝 x, ∀ t, z ∈ convexHull ℝ (range (F.vertex t)) →
      x ∈ convexHull ℝ (range (F.vertex t)) := by
  refine eventually_all.2 fun t => ?_
  by_cases h : x ∈ convexHull ℝ (range (F.vertex t))
  · exact .of_forall fun _ _ => h
  · filter_upwards [((finite_range _).isCompact_convexHull ℝ).isClosed.isOpen_compl.mem_nhds h]
      with z hz hz'
    exact absurd hz' hz

/-- Near an inner point of a binding the foam consists of the half-planes of the sides along it. -/
private theorem eventually_binding (hF : F.IsEmbedded id) {s : F.Side} {x : F.polyhedron}
    (hx : x.1 ∈ F.openEdge s)
    (hw : ∀ r ∈ sidesAlong F.vertex s, ∃ w, det3 (axis s) (wing s r) w ≠ 0) :
    ∀ᶠ z in 𝓝 (F.placement id x),
      (∀ t, z ∈ convexHull ℝ (range (F.vertex t)) → ∃ r ∈ sidesAlong F.vertex s, r.1 = t) ∧
        ∀ r ∈ sidesAlong F.vertex s, (z - F.placement id x ∈ page (axis s) (wing s r) ↔
          z ∈ convexHull ℝ (range (F.vertex r.1))) ∧
            (z - F.placement id x ∈ innerPage (axis s) (wing s r) →
              z ∈ openTriangle (F.vertex r.1)) := by
  refine (eventually_mem_of_mem (F := F) _).mono (fun z hz t ht => ?_) |>.and
    ((eventually_all_finset _).2 fun r hr => ?_)
  · obtain ⟨r, h1, h2⟩ := exists_side_of_openEdge x.2 hx ((placement_mem_iff hF x t).1 (hz t ht))
    exact ⟨r, mem_sidesAlong.2 h2, h1⟩
  · obtain ⟨w, hw⟩ := hw r hr
    exact eventually_mem_of_wing (mem_sidesAlong.1 hr) (placement_mem_openSegment hx) hw

/-- The positive side of a triangle at a thin side. -/
private theorem det3_thin {s r : F.Side} (hr : edge F.vertex r = edge F.vertex s)
    (ht : tail F.vertex r = head F.vertex s) (v : (ℝ × ℝ) × ℝ) :
    det3 (F.vertex r.1 1 - F.vertex r.1 0) (F.vertex r.1 2 - F.vertex r.1 0) v =
      det3 (axis s) (wing s r) v := by
  obtain ⟨h1, h2⟩ | ⟨-, h2⟩ := ends_of_edge_eq hr
  · exact absurd (h1.symm.trans ht) (tail_ne_head s)
  · rw [← det3_triangle _ r.2, axis, wing, ← ht, ← h2, tail, head]

private theorem det3_sub_eq {d u x y z : (ℝ × ℝ) × ℝ} (h : z - x ∈ innerPage d u) :
    det3 d u (y - z) = det3 d u (y - x) := by
  obtain ⟨a, t, -, h⟩ := h
  rw [← sub_sub_sub_cancel_right y z x, h]
  simp only [det3, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

private theorem mem_innerPage {d u v z : (ℝ × ℝ) × ℝ} (hz : z ∈ page d u) (hv : z ∉ page d v) :
    z ∈ innerPage d u := by
  obtain ⟨a, t, ha, rfl⟩ := hz
  refine ⟨a, t, ha.lt_of_ne' fun h => hv ⟨0, t, le_rfl, by rw [h, zero_smul, zero_smul]⟩, rfl⟩

private theorem exists_det3_ne_zero {d u v w : (ℝ × ℝ) × ℝ} (h : RightHandOrder d u v w) :
    ∃ z, det3 d u z ≠ 0 := by
  obtain h | h | h := h
  · exact ⟨_, h.1.ne'⟩
  · exact ⟨w, by rw [det3_swap]; linarith [h.2]⟩
  · exact ⟨_, h.2.ne'⟩

private theorem triple_rotate {ι : Type*} [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι) = {b, c, a} := by
  rw [Finset.insert_comm, Finset.pair_comm]

/-- The homeomorphism `h` of space carries the foam `F` to the foam `G`: it takes the facets onto
facets of the same thickness, and with their positive sides, those from which the corners of their
triangles run counterclockwise.  The triangles of the two foams need not correspond. -/
structure IsCarriedTo (F G : Foam ((ℝ × ℝ) × ℝ)) (h : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ)
    (σ : Facet F.vertex ≃ Facet G.vertex) : Prop where
  /-- Every facet is taken to the corresponding one. -/
  image_region : ∀ f, h '' F.region f = G.region (σ f)
  /-- The thicknesses are kept. -/
  thickness_eq : ∀ f, G.thickness (σ f) = F.thickness f
  /-- The positive sides of the facets are taken to the positive sides. -/
  side : ∀ t t', ∀ z ∈ openTriangle (F.vertex t), h z ∈ openTriangle (G.vertex t') →
    ∀ᶠ y in 𝓝 z, 0 < det3 (F.vertex t 1 - F.vertex t 0) (F.vertex t 2 - F.vertex t 0) (y - z) →
      0 < det3 (G.vertex t' 1 - G.vertex t' 0) (G.vertex t' 2 - G.vertex t' 0) (h y - h z)

namespace IsCarriedTo

variable {h : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ} {σ : Facet F.vertex ≃ Facet G.vertex}
  (e : F.IsCarriedTo G h σ)
include e

/-- The facets correspond pointwise. -/
theorem mem_region_iff {f : Facet F.vertex} {z : (ℝ × ℝ) × ℝ} :
    h z ∈ G.region (σ f) ↔ z ∈ F.region f := by
  rw [← e.image_region, h.injective.mem_set_image]

/-- An inner point of a triangle goes to a point of the corresponding facet only. -/
private theorem facet_eq (hF : F.IsEmbedded id) {t : Fin F.numTriangles} {t' : Fin G.numTriangles}
    {z : (ℝ × ℝ) × ℝ} (hz : z ∈ openTriangle (F.vertex t))
    (hz' : h z ∈ convexHull ℝ (range (G.vertex t'))) : G.facet t' = σ (F.facet t) := by
  obtain ⟨f, hf⟩ := σ.surjective (G.facet t')
  obtain ⟨t₀, rfl, h2⟩ := Foam.mem_region_iff.1
    (e.mem_region_iff.1 (Foam.mem_region_iff.2 ⟨t', hf.symm, hz'⟩))
  rw [← hf, eq_of_mem_openTriangle hF hz h2]

/-- Where a binding is taken to a binding, the facets are not exchanged. -/
private theorem false_of_sides (hF : F.IsEmbedded id) (hG : G.IsEmbedded id) {s a b c : F.Side}
    {r a' b' c' : G.Side} (hs : sidesAlong F.vertex s = {a, b, c})
    (hr : sidesAlong G.vertex r = {a', b', c'})
    {x : F.polyhedron} {y : G.polyhedron} (hx : x.1 ∈ F.openEdge s) (hy : y.1 ∈ G.openEdge r)
    (hxy : h (F.placement id x) = G.placement id y)
    (ha : σ (F.facet a.1) = G.facet a'.1) (hb : σ (F.facet b.1) = G.facet b'.1)
    (hab : G.facet a'.1 ≠ G.facet b'.1) (hac : G.facet a'.1 ≠ G.facet c'.1)
    (hbc : G.facet b'.1 ≠ G.facet c'.1)
    (hthin : tail F.vertex a = head F.vertex s) (hthin' : tail G.vertex a' = head G.vertex r)
    (ho : RightHandOrder (axis s) (wing s a) (wing s b) (wing s c))
    (huv : 0 < det3 (axis s) (wing s a) (wing s b))
    (ho' : RightHandOrder (axis r) (wing r a') (wing r c') (wing r b')) : False := by
  have hF' := eventually_binding hF hx fun m hm => by
    simp only [hs, Finset.mem_insert, Finset.mem_singleton] at hm
    obtain rfl | rfl | rfl := hm
    exacts [exists_det3_ne_zero ho, exists_det3_ne_zero ho.rotate,
      exists_det3_ne_zero ho.rotate.rotate]
  have hG' := eventually_binding hG hy fun m hm => by
    simp only [hr, Finset.mem_insert, Finset.mem_singleton] at hm
    obtain rfl | rfl | rfl := hm
    exacts [exists_det3_ne_zero ho', exists_det3_ne_zero ho'.rotate.rotate,
      exists_det3_ne_zero ho'.rotate]
  rw [← hxy] at hG'
  replace hG' := (h.continuous.tendsto _).eventually hG'
  simp only [hs, hr, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left] at hF' hG'
  have hex {t : Fin F.numTriangles} {z} (hz : z ∈ openTriangle (F.vertex t)) :
      ∃ t', G.facet t' = σ (F.facet t) ∧ h z ∈ convexHull ℝ (range (G.vertex t')) :=
    Foam.mem_region_iff.1
      (e.mem_region_iff.2 (Foam.mem_region_iff.2 ⟨t, rfl, openTriangle_subset hz⟩))
  refine false_of_pages h.continuous ho huv ho' (x := F.placement id x) ?_ ?_ ?_
  · filter_upwards [hF', hG'] with z ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩ hza hzb hzc
    have key : ∀ t', h z ∉ convexHull ℝ (range (G.vertex t')) := fun t' ht' => by
      obtain ⟨f, hf⟩ := σ.surjective (G.facet t')
      obtain ⟨t, -, ht⟩ := Foam.mem_region_iff.1
        (e.mem_region_iff.1 (Foam.mem_region_iff.2 ⟨t', hf.symm, ht'⟩))
      obtain rfl | rfl | rfl := h1 t ht
      exacts [hza (h2.1.2 ht), hzb (h3.1.2 ht), hzc (h4.1.2 ht)]
    exact ⟨fun h => key _ (h2'.1.1 h), fun h => key _ (h4'.1.1 h)⟩
  · filter_upwards [hF', hG'] with z ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩ hz
    have hf {t'} := e.facet_eq (t' := t') hF (h3.2 hz)
    rw [hb] at hf
    obtain ⟨t', -, ht'⟩ := hex (h3.2 hz)
    refine mem_innerPage (h3'.1.2 ?_) fun h => hab (hf (h2'.1.1 h))
    obtain rfl | rfl | rfl := h1' t' ht'
    exacts [absurd (hf ht') hab, ht', absurd (hf ht').symm hbc]
  · filter_upwards [hF', hG'] with z ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩ hz
    have hf {t'} := e.facet_eq (t' := t') hF (h2.2 hz)
    rw [ha] at hf
    obtain ⟨t', -, ht'⟩ := hex (h2.2 hz)
    have hz' := mem_innerPage (h2'.1.2 (by
      obtain rfl | rfl | rfl := h1' t' ht'
      exacts [ht', absurd (hf ht').symm hab, absurd (hf ht').symm hac])) fun h =>
        hab (hf (h3'.1.1 h)).symm
    refine ⟨hz', ?_⟩
    filter_upwards [e.side _ _ z (h2.2 hz) (h2'.2 hz')] with y hy
    have hsa : edge F.vertex a = edge F.vertex s := mem_sidesAlong.1 (by simp [hs])
    have hra : edge G.vertex a' = edge G.vertex r := mem_sidesAlong.1 (by simp [hr])
    rwa [det3_thin hsa hthin, det3_thin hra hthin', det3_sub_eq hz, det3_sub_eq hz'] at hy

/-- **A foam that is carried to another one is homeomorphic to it**, with the cyclic orders at the
bindings. -/
theorem exists_homeo (hF : F.IsEmbedded id) (hG : G.IsEmbedded id) :
    ∃ E : F.Homeo G, E.facetEquiv = σ := by
  have hF' := ((F.isEmbedded_iff_isEmbedding id).1 hF).1
  have hG' := ((G.isEmbedded_iff_isEmbedding id).1 hG).1
  have himage : h '' range (F.placement id) = range (G.placement id) := by
    rw [range_placement, range_placement, image_iUnion, ← σ.surjective.iUnion_comp]
    exact iUnion_congr e.image_region
  let E := hF'.toHomeomorph.trans ((h.image _).trans
    ((Homeomorph.setCongr himage).trans hG'.toHomeomorph.symm))
  have hE (x) : G.placement id (E x) = h (F.placement id x) :=
    congrArg Subtype.val (hG'.toHomeomorph.apply_symm_apply _)
  have hmem (f x) : (E x).1 ∈ G.facetSpace (σ f) ↔ x.1 ∈ F.facetSpace f := by
    rw [← placement_mem_region_iff hG, ← placement_mem_region_iff hF, hE, e.mem_region_iff]
  refine ⟨⟨E, σ, hmem, e.thickness_eq, fun s r hs hr x hx hy => ?_⟩, rfl⟩
  by_contra hne
  have hmem' (f) := (mem_facetSpace_iff_of_openEdge (E x).2 hr.1 hy).symm.trans
    ((hmem f x).trans (mem_facetSpace_iff_of_openEdge x.2 hs.1 hx))
  have hF0 : F.thickness (F.facet s.1) = F.thickness (F.facet (F.prev s).1) +
    F.thickness (F.facet (F.prev (F.prev s)).1) := F.flow s hs
  have hG0 : G.thickness (G.facet r.1) = G.thickness (G.facet (G.prev r).1) +
    G.thickness (G.facet (G.prev (G.prev r)).1) := G.flow r hr
  have hF1 := F.thickness_pos (F.facet (F.prev s).1)
  have hF2 := F.thickness_pos (F.facet (F.prev (F.prev s)).1)
  have hG1 := G.thickness_pos (G.facet (G.prev r).1)
  have hG2 := G.thickness_pos (G.facet (G.prev (G.prev r)).1)
  have h0 := (hmem' _).2 (.inl rfl)
  have h1 := (hmem' _).2 (.inr (.inl rfl))
  have h2 := (hmem' _).2 (.inr (.inr rfl))
  have t0 := e.thickness_eq (F.facet s.1)
  have t1 := e.thickness_eq (F.facet (F.prev s).1)
  have t2 := e.thickness_eq (F.facet (F.prev (F.prev s)).1)
  have k0 : σ (F.facet s.1) = G.facet r.1 := by
    have t := e.thickness_eq (σ.symm (G.facet r.1))
    rw [σ.apply_symm_apply] at t
    obtain h | h | h := (hmem' (σ.symm (G.facet r.1))).1 (.inl (σ.apply_symm_apply _))
    · rw [← h, σ.apply_symm_apply]
    all_goals
      rw [h] at t
      obtain h0 | h0 | h0 := h0
      · exact h0
      all_goals
        rw [h0] at t0
        omega
  have k1 : σ (F.facet (F.prev s).1) = G.facet (G.prev (G.prev r)).1 := by
    refine (h1.resolve_left fun h => ?_).resolve_left hne
    rw [h] at t1
    rw [k0] at t0
    omega
  have k2 : σ (F.facet (F.prev (F.prev s)).1) = G.facet (G.prev r).1 := by
    obtain h | h | h := (hmem' (σ.symm (G.facet (G.prev r).1))).1
      (.inr (.inl (σ.apply_symm_apply _))) <;> rw [σ.symm_apply_eq] at h
    · rw [← h] at k0
      rw [k0] at hG0
      omega
    · exact absurd h.symm hne
    · exact h.symm
  have hr01 : G.facet r.1 ≠ G.facet (G.prev r).1 := fun h => by rw [h] at hG0; omega
  have hr02 : G.facet r.1 ≠ G.facet (G.prev (G.prev r)).1 := fun h => by rw [h] at hG0; omega
  have hr12 : G.facet (G.prev r).1 ≠ G.facet (G.prev (G.prev r)).1 := fun h => hne (k1.trans h.symm)
  obtain ⟨hs1, -, hs2, -⟩ := ends_of_thick hs
  obtain ⟨hr1, -, hr2, -⟩ := ends_of_thick hr
  have hs3 := (sidesAlong_of_binding hs.1).2.2.2
  have hr3 := (sidesAlong_of_binding hr.1).2.2.2
  have ho : RightHandOrder (axis s) (wing s s) (wing s (F.prev s)) (wing s (F.prev (F.prev s))) :=
    hF.2.2.2 s hs
  have ho' : RightHandOrder (axis r) (wing r r) (wing r (G.prev r)) (wing r (G.prev (G.prev r))) :=
    hG.2.2.2 r hr
  have huv : 0 < det3 (axis s) (wing s (F.prev s)) (wing s (F.prev (F.prev s))) ∨
      0 < det3 (axis s) (wing s (F.prev (F.prev s))) (wing s s) :=
    ho.elim (fun h => .inl h.2) fun h => h.elim (fun h => .inl h.1) fun h => .inr h.1
  obtain huv | huv := huv
  · exact e.false_of_sides hF hG (hs3.trans (triple_rotate _ _ _))
      ((hr3.trans (triple_rotate _ _ _)).trans (Finset.insert_comm _ _ _)) hx hy (hE x).symm k1 k2
      hr12.symm hr02.symm hr01.symm hs1 hr2 ho.rotate huv ho'.rotate.rotate
  · exact e.false_of_sides hF hG ((hs3.trans (triple_rotate _ _ _)).trans (triple_rotate _ _ _))
      (hr3.trans (Finset.insert_comm _ _ _)) hx hy (hE x).symm k2 k0 hr01.symm hr12 hr02 hs2 hr1
      ho.rotate.rotate huv ho'.rotate

end IsCarriedTo

end Foam

/-- The homeomorphism `h` of space carries the decorated foam `F` to the decorated foam `G`. -/
structure DecoratedFoam.IsCarriedTo (F G : DecoratedFoam ((ℝ × ℝ) × ℝ))
    (h : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ) (σ : Facet F.vertex ≃ Facet G.vertex) : Prop
    extends F.toFoam.IsCarriedTo G.toFoam h σ where
  /-- The decorations are kept. -/
  decoration_eq : ∀ f, (G.decoration (σ f)).1 =
    MvPolynomial.rename (Fin.cast (thickness_eq f).symm) (F.decoration f).1

/-- The identity carries a foam to itself. -/
theorem DecoratedFoam.IsCarriedTo.refl {F : DecoratedFoam ((ℝ × ℝ) × ℝ)} (hF : F.IsEmbedded id) :
    F.IsCarriedTo F (Homeomorph.refl _) (Equiv.refl _) where
  image_region _ := image_id _
  thickness_eq _ := rfl
  side t t' z hz hz' := by
    obtain rfl := F.toFoam.eq_of_mem_openTriangle hF hz (openTriangle_subset hz')
    exact .of_forall fun _ => id
  decoration_eq f := (MvPolynomial.rename_id_apply _).symm

/-- **Carried foams have the same evaluation.** -/
theorem DecoratedFoam.IsCarriedTo.evaluation_eq {F G : DecoratedFoam ((ℝ × ℝ) × ℝ)}
    {h : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ} {σ : Facet F.vertex ≃ Facet G.vertex}
    (e : F.IsCarriedTo G h σ) (hF : F.IsClosed) (hG : G.IsClosed) (hF' : F.IsEmbedded id)
    (hG' : G.IsEmbedded id) (N : ℕ) : F.evaluation N = G.evaluation N := by
  obtain ⟨E, rfl⟩ := e.exists_homeo hF' hG'
  exact evaluation_eq_of_homeo hF hG E e.decoration_eq N

end GlFoam
