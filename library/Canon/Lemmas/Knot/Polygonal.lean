/-
First properties of polygonal knots and links.
-/
import Canon.Knot.Polygonal
import Canon.Surface.Curve
import Canon.Lemmas.Knot.ClosedPolygon

/-!
# Properties of polygonal knots and links

* `Knot.image_polygonPath`: the points of a closed polygonal path form the union of its edges.
* `Knot.IsPolygonal.isSimpleClosedCurve`: a polygonal knot in a Hausdorff topological vector space
  is a simple closed curve, hence compact, connected and infinite.
* `Knot.isPolygonal_triangle`: the boundary of a nondegenerate triangle is a polygonal knot.
* `Knot.IsPolygonal.map`: injective affine maps carry polygonal knots to polygonal knots.
* `Knot.not_isPolygonal_segment`, `Knot.IsPolygonal.not_subset_sphere`: a straight segment is not
  a polygonal knot, and no polygonal knot lies on a round sphere.
* `Knot.isPolygonalLink_zero`, `Knot.isPolygonalLink_one`: polygonal links with no component and
  with one component.
* `Knot.isPolygonalLink_iff_exists_vertices`: a polygonal link with `k` components is given by `k`
  lists of vertices whose closed polygons are simple and pairwise disjoint.
-/

open Set

namespace Knot

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- The closed polygonal path is given edge by edge by affine interpolation. -/
theorem polygonPath_apply (v : Fin (n + 1) → E) (i : Fin (n + 1)) (s : ℝ) :
    polygonPath v (i, s) = AffineMap.lineMap (v i) (v (i + 1)) s := rfl

/-- The `i`-th edge of a closed polygonal path starts at the vertex `v i`. -/
@[simp] theorem polygonPath_zero (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    polygonPath v (i, 0) = v i := by
  simp [polygonPath_apply]

/-- The `i`-th edge of a closed polygonal path ends at the next vertex `v (i + 1)`. -/
@[simp] theorem polygonPath_one (v : Fin (n + 1) → E) (i : Fin (n + 1)) :
    polygonPath v (i, 1) = v (i + 1) := by
  simp [polygonPath_apply]

/-- The points of a closed polygonal path, each edge being run through with its parameter in
`[0, 1)`, form the union of the closed edges. -/
theorem image_polygonPath (v : Fin (n + 1) → E) :
    polygonPath v '' (univ ×ˢ Ico (0 : ℝ) 1) = ⋃ i, segment ℝ (v i) (v (i + 1)) :=
  closedPolygon_image v (polygonPath v) fun _ _ => rfl

/-- A polygonal knot is the union of the edges of a closed polygon. -/
theorem IsPolygonal.exists_eq_iUnion_segment {K : Set E} (h : IsPolygonal K) :
    ∃ (n : ℕ) (v : Fin (n + 1) → E), K = ⋃ i, segment ℝ (v i) (v (i + 1)) := by
  obtain ⟨n, v, -, rfl⟩ := h
  exact ⟨n, v, image_polygonPath v⟩

/-- A polygonal knot is not empty. -/
theorem IsPolygonal.nonempty {K : Set E} (h : IsPolygonal K) : K.Nonempty := by
  obtain ⟨n, v, -, rfl⟩ := h
  exact ⟨polygonPath v (0, 0), (0, 0), ⟨mem_univ _, by simp⟩, rfl⟩

/-- Consecutive vertices of a simple closed polygon are distinct. -/
theorem polygonPath_vertex_ne {v : Fin (n + 1) → E}
    (h : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) (i : Fin (n + 1)) : v i ≠ v (i + 1) :=
  closedPolygon_vertex_ne v (polygonPath v) (fun _ _ => rfl) h i

/-- A simple closed polygon has at least three vertices. -/
theorem two_le_of_injOn_polygonPath {v : Fin (n + 1) → E}
    (h : InjOn (polygonPath v) (univ ×ˢ Ico (0 : ℝ) 1)) : 2 ≤ n :=
  closedPolygon_two_le v (polygonPath v) (fun _ _ => rfl) h

/-- An injective affine map carries polygonal knots to polygonal knots. -/
theorem IsPolygonal.map {F : Type*} [AddCommGroup F] [Module ℝ F] {K : Set E} (h : IsPolygonal K)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) : IsPolygonal (f '' K) := by
  obtain ⟨n, v, hinj, rfl⟩ := h
  have hcomp : ∀ p, polygonPath (f ∘ v) p = f (polygonPath v p) := by
    intro p
    simp [polygonPath, AffineMap.apply_lineMap]
  refine ⟨n, f ∘ v, ?_, ?_⟩
  · intro p hp q hq hpq
    rw [hcomp, hcomp] at hpq
    exact hinj hp hq (hf hpq)
  · rw [image_image]
    exact image_congr fun p _ => hcomp p

/-- The boundary of a nondegenerate triangle is a polygonal knot. -/
theorem isPolygonal_triangle {a b c : E} (h : AffineIndependent ℝ ![a, b, c]) :
    IsPolygonal (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a) :=
  ⟨2, ![a, b, c], closedPolygon_triangle_injOn a b c h (polygonPath ![a, b, c]) fun _ _ => rfl,
    closedPolygon_triangle_image a b c (polygonPath ![a, b, c]) fun _ _ => rfl⟩

section Topology

variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [T2Space E]

/-- A polygonal knot in a Hausdorff topological vector space is a simple closed curve: the image
of a topological embedding of the circle. -/
theorem IsPolygonal.isSimpleClosedCurve {K : Set E} (h : IsPolygonal K) :
    Surface.IsSimpleClosedCurve K := by
  obtain ⟨n, v, hinj, rfl⟩ := h
  exact closedPolygon_exists_circle_embedding v (polygonPath v) (fun _ _ => rfl) hinj

/-- A polygonal knot is compact. -/
theorem IsPolygonal.isCompact {K : Set E} (h : IsPolygonal K) : IsCompact K := by
  obtain ⟨γ, hγ, rfl⟩ := h.isSimpleClosedCurve
  exact isCompact_range hγ.continuous

/-- A polygonal knot is closed. -/
theorem IsPolygonal.isClosed {K : Set E} (h : IsPolygonal K) : IsClosed K :=
  h.isCompact.isClosed

/-- A polygonal knot is connected. -/
theorem IsPolygonal.isConnected {K : Set E} (h : IsPolygonal K) : IsConnected K := by
  obtain ⟨γ, hγ, rfl⟩ := h.isSimpleClosedCurve
  exact isConnected_range hγ.continuous

/-- A straight segment is not a polygonal knot. -/
theorem not_isPolygonal_segment (a b : E) : ¬ IsPolygonal (segment ℝ a b) := by
  rintro ⟨n, v, hinj, h⟩
  exact closedPolygon_image_ne_segment v (polygonPath v) (fun _ _ => rfl) hinj a b h

end Topology

/-- No polygonal knot lies on a round sphere of a strictly convex normed space: the midpoint of
an edge is strictly inside the sphere. -/
theorem IsPolygonal.not_subset_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [StrictConvexSpace ℝ V] {K : Set V} (h : IsPolygonal K) (c : V) (r : ℝ) :
    ¬ K ⊆ Metric.sphere c r := by
  obtain ⟨n, v, hinj, rfl⟩ := h
  exact closedPolygon_not_subset_sphere v (polygonPath v) (fun _ _ => rfl) hinj c r

/-- A polygonal link without components is empty, and conversely. -/
theorem isPolygonalLink_zero {L : Set E} : IsPolygonalLink L 0 ↔ L = ∅ := by
  constructor
  · rintro ⟨K, -, -, rfl⟩
    simp
  · rintro rfl
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- A polygonal link with one component is a polygonal knot, and conversely. -/
theorem isPolygonalLink_one {L : Set E} : IsPolygonalLink L 1 ↔ IsPolygonal L := by
  constructor
  · rintro ⟨K, hK, -, rfl⟩
    have : ⋃ i, K i = K 0 := by
      ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => by rwa [Subsingleton.elim i 0] at hi, fun hx => ⟨0, hx⟩⟩
    rw [this]
    exact hK 0
  · intro h
    refine ⟨fun _ => L, fun _ => h, ?_, ?_⟩
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
    · ext x
      simp

/-- A subset is a polygonal link with `k` components exactly when it is the set of
points of `k` closed polygons, given by their lists of vertices, such that no point lies on two of
the polygons or twice on one of them. -/
theorem isPolygonalLink_iff_exists_vertices {L : Set E} {k : ℕ} :
    IsPolygonalLink L k ↔ ∃ (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → E),
      InjOn (fun p : (Σ j : Fin k, Fin (m j + 1)) × ℝ => polygonPath (v p.1.1) (p.1.2, p.2))
        (univ ×ˢ Ico (0 : ℝ) 1) ∧
      (fun p : (Σ j : Fin k, Fin (m j + 1)) × ℝ => polygonPath (v p.1.1) (p.1.2, p.2)) ''
        (univ ×ˢ Ico (0 : ℝ) 1) = L := by
  constructor
  · rintro ⟨K, hK, hd, rfl⟩
    choose m v hinj himg using hK
    refine ⟨m, v, (injOn_sigma_prod_iff (fun j => polygonPath (v j)) _).2 ⟨hinj, ?_⟩, ?_⟩
    · rwa [show (fun j => polygonPath (v j) '' (univ ×ˢ Ico (0 : ℝ) 1)) = K from funext himg]
    · rw [image_sigma_prod fun j => polygonPath (v j)]
      exact iUnion_congr himg
  · rintro ⟨m, v, hinj, rfl⟩
    obtain ⟨h1, h2⟩ := (injOn_sigma_prod_iff (fun j => polygonPath (v j)) _).1 hinj
    exact ⟨fun j => polygonPath (v j) '' (univ ×ˢ Ico (0 : ℝ) 1), fun j => ⟨m j, v j, h1 j, rfl⟩,
      h2, image_sigma_prod (fun j => polygonPath (v j)) _⟩

end Knot
