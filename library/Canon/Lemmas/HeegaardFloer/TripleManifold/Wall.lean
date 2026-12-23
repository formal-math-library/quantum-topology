/-
A wall in the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Contraction
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.TopManifold.CollarSqueeze

/-!
# A wall in the four-manifold of a Heegaard triple

The median through the last vertex divides the triangle, and the part of the four-manifold of a
Heegaard triple over the median divides the manifold.  We describe a neighbourhood of this wall by a
function `W`: the manifold is covered by the half `W < 1 / 4`, which contains the fibre over the
second vertex, and the half `0 < W`, which contains the fibre over the first one.  In their
intersection the collars of the two handlebodies that meet the wall in their boundaries only are
squeezed to these boundaries.  The wall ends on the boundary of the manifold in the surface over the
last vertex, where the halves contain the first and the second handlebody.

## Main definitions

* `FloerAnalysis.TripleManifold.IsWall h ρ G W H`: the function and the squeezing deformation.
* `FloerAnalysis.TripleManifold.edge h`: the surface over the last vertex.

## Main results

* `FloerAnalysis.TripleManifold.exists_isWall`: there is a wall.
* `FloerAnalysis.TripleManifold.IsWall.isCarriedBy_wing`: the handlebodies in the two halves.
* `FloerAnalysis.TripleManifold.IsWall.range_map_wall`: the third handlebody in the wall.
-/

open Set Topology Function AlgebraicTopology
open BordismPresentation.SignatureLayer
open scoped unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} [TopologicalSpace S] {d : ℕ} {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] {h : Space ι ≃ₜ X}

/-- The function `W` is positive on the side of the first vertex and, below `1 / 4`, on that of the
second one, and the deformation `H` squeezes the collars of the handlebodies to the product. -/
structure IsWall (h : Space ι ≃ₜ X) (ρ : C(Manifold3.handlebody d, ℝ))
    (G : C(I × Manifold3.handlebody d, Manifold3.handlebody d)) (W : C(X, ℝ))
    (H : C(I × X, X)) : Prop where
  /-- The function on the product of the triangle and the surface. -/
  wall_base : ∀ q, W (base h q) = 2 * (coord 0 q.1 - coord 1 q.1) + 1 / 8
  /-- The function on the product of a side and its handlebody. -/
  wall_handle : ∀ i q, W (handle h i q) =
    2 * (coord 0 q.1 - coord 1 q.1) + 1 / 8 + (![-1, 1, 0] : Fin 3 → ℝ) i * ρ q.2
  /-- The deformation fixes the product of the triangle and the surface. -/
  push_base : ∀ s q, H (s, base h q) = base h q
  /-- The deformation of the product of a side and its handlebody is that of the handlebody. -/
  push_handle : ∀ i s q, H (s, handle h i q) = handle h i (q.1, G (s, q.2))

/-- **There is a wall.** -/
theorem exists_isWall [CompactSpace S] [T2Space X] [Nonempty X] (hι : ∀ i, Injective (ι i))
    {Y : Set (Manifold3.handlebody d)} {ρ : C(Manifold3.handlebody d, ℝ)}
    {G : C(I × Manifold3.handlebody d, Manifold3.handlebody d)}
    (hρ : TopManifold.IsCollarSqueeze Y ρ G) (hY : ∀ i p, ι i p ∈ Y) :
    ∃ (W : C(X, ℝ)) (H : C(I × X, X)), IsWall h ρ G W H := by
  have hc := fun i => (contDiff_coord i).continuous
  obtain ⟨W, hW, hW₀, hWi⟩ := exists_continuousOn_lift h hι univ
    (f₀ := fun z => 2 * (coord 0 z.2.1 - coord 1 z.2.1) + 1 / 8)
    (f := fun i z => 2 * (coord 0 z.2.1 - coord 1 z.2.1) + 1 / 8 +
      (![-1, 1, 0] : Fin 3 → ℝ) i * ρ z.2.2) (by fun_prop) (fun i _ => by fun_prop)
    fun i _ s t p => by
      rw [hρ.eq_zero _ (hY i p), mul_zero, add_zero]
  obtain ⟨H, hH, hH₀, hHi⟩ := exists_continuousOn_lift h hι univ
    (f₀ := fun z => base h z.2) (f := fun i z => handle h i (z.2.1, G (z.1, z.2.2)))
    (by fun_prop) (fun i _ => by fun_prop)
    fun i _ s t p => by
      rw [hρ.fixed _ _ (hY i p)]
      exact base_eq_handle h i t p
  rw [part_univ, univ_prod_univ, continuousOn_univ] at hW hH
  exact ⟨⟨fun x => W (0, x), by fun_prop⟩, ⟨H, hH⟩, hW₀ 0, fun i => hWi i (mem_univ i) 0, hH₀,
    fun i => hHi i (mem_univ i)⟩

variable {Y : Set (Manifold3.handlebody d)} {ρ : C(Manifold3.handlebody d, ℝ)}
  {G : C(I × Manifold3.handlebody d, Manifold3.handlebody d)} {W : C(X, ℝ)} {H : C(I × X, X)}

/-! ### The deformation -/

/-- The deformation starts at the identity. -/
theorem IsWall.push_zero (hw : IsWall h ρ G W H) (hρ : TopManifold.IsCollarSqueeze Y ρ G) (x : X) :
    H (0, x) = x := by
  rcases (part_univ h).symm ▸ mem_univ x with ⟨q, rfl⟩ | hx
  · exact hw.push_base 0 q
  · obtain ⟨i, -, q, rfl⟩ := mem_iUnion₂.1 hx
    rw [hw.push_handle, hρ.start]

/-- The deformation does not move the projection to the triangle. -/
theorem IsWall.shadow_push (hw : IsWall h ρ G W H) (s : I) (x : X) :
    shadow h (H (s, x)) = shadow h x := by
  rcases (part_univ h).symm ▸ mem_univ x with ⟨q, rfl⟩ | hx
  · rw [hw.push_base]
  · obtain ⟨i, -, q, rfl⟩ := mem_iUnion₂.1 hx
    rw [hw.push_handle, shadow_handle, shadow_handle]

/-- The wall at the side opposite to the first vertex. -/
theorem IsWall.wall_handle_zero (hw : IsWall h ρ G W H) (q : side 0 × Manifold3.handlebody d) :
    W (handle h 0 q) = -(2 * coord 1 q.1) + 1 / 8 - ρ q.2 := by
  rw [hw.wall_handle, q.1.2.2]
  simp [sub_eq_add_neg]

/-- The wall at the side opposite to the second vertex. -/
theorem IsWall.wall_handle_one (hw : IsWall h ρ G W H) (q : side 1 × Manifold3.handlebody d) :
    W (handle h 1 q) = 2 * coord 0 q.1 + 1 / 8 + ρ q.2 := by
  rw [hw.wall_handle, q.1.2.2]
  simp

/-- The wall at the side opposite to the last vertex. -/
theorem IsWall.wall_handle_two (hw : IsWall h ρ G W H) (q : side 2 × Manifold3.handlebody d) :
    W (handle h 2 q) = 2 * (coord 0 q.1 - coord 1 q.1) + 1 / 8 := by
  rw [hw.wall_handle]
  simp

/-- **The ends of the deformation.**  A point ends in a part of the manifold when in the other
pieces it lies near the wall. -/
theorem IsWall.push_mem_part (hw : IsWall h ρ G W H) (hρ : TopManifold.IsCollarSqueeze Y ρ G)
    (hY : ∀ i, Y ⊆ range (ι i)) {J : Set (Fin 3)} {x : X} (h0 : 0 ∈ J ∨ 0 < W x)
    (h1 : 1 ∈ J ∨ W x < 1 / 4) (h2 : 2 ∈ J ∨ coord 2 (shadow h x) ≠ 0) : H (1, x) ∈ part h J := by
  rcases (part_univ h).symm ▸ mem_univ x with ⟨q, rfl⟩ | hx
  · exact Or.inl ⟨q, (hw.push_base 1 q).symm⟩
  obtain ⟨i, -, q, rfl⟩ := mem_iUnion₂.1 hx
  rw [hw.push_handle]
  by_cases hi : i ∈ J
  · exact Or.inr (mem_iUnion₂.2 ⟨i, hi, _, rfl⟩)
  obtain ⟨p, hp⟩ := hY i (hρ.end_mem q.2 (by
    fin_cases i
    · have h3 : 0 < W (handle h 0 q) := h0.resolve_left hi
      rw [hw.wall_handle_zero] at h3
      linarith [q.1.2.1 1]
    · have h3 : W (handle h 1 q) < 1 / 4 := h1.resolve_left hi
      rw [hw.wall_handle_one] at h3
      linarith [q.1.2.1 0]
    · rw [shadow_handle] at h2
      exact (h2.resolve_left hi q.1.2.2).elim))
  exact Or.inl ⟨(⟨q.1, q.1.2.1⟩, p), by rw [← hp]; exact base_eq_handle h i q.1 p⟩

/-- The deformation does not leave the neighbourhood of the wall. -/
theorem IsWall.push_mem_Ioo (hw : IsWall h ρ G W H) (hρ : TopManifold.IsCollarSqueeze Y ρ G)
    {x : X} (h0 : 0 < W x) (h1 : W x < 1 / 4) (s : I) :
    0 < W (H (s, x)) ∧ W (H (s, x)) < 1 / 4 := by
  rcases (part_univ h).symm ▸ mem_univ x with ⟨q, rfl⟩ | hx
  · rw [hw.push_base]
    exact ⟨h0, h1⟩
  obtain ⟨i, -, q, rfl⟩ := mem_iUnion₂.1 hx
  have h2 := hρ.height_le s q.2
  have h3 := hρ.nonneg (G (s, q.2))
  rw [hw.push_handle]
  fin_cases i
  · change 0 < W (handle h 0 q) at h0
    change W (handle h 0 q) < 1 / 4 at h1
    change 0 < W (handle h 0 _) ∧ W (handle h 0 _) < 1 / 4
    rw [hw.wall_handle_zero] at h0 h1 ⊢
    exact ⟨by linarith, by linarith [q.1.2.1 1]⟩
  · change 0 < W (handle h 1 q) at h0
    change W (handle h 1 q) < 1 / 4 at h1
    change 0 < W (handle h 1 _) ∧ W (handle h 1 _) < 1 / 4
    rw [hw.wall_handle_one] at h0 h1 ⊢
    exact ⟨by linarith [q.1.2.1 0], by linarith⟩
  · change 0 < W (handle h 2 q) at h0
    change W (handle h 2 q) < 1 / 4 at h1
    change 0 < W (handle h 2 _) ∧ W (handle h 2 _) < 1 / 4
    rw [hw.wall_handle_two] at h0 h1 ⊢
    exact ⟨h0, h1⟩

/-! ### The fibre over the last vertex -/

/-- The projections of the points near the wall lie near the median. -/
theorem IsWall.abs_coord_sub_lt (hw : IsWall h ρ G W H) (hρ : TopManifold.IsCollarSqueeze Y ρ G)
    {x : X} (h0 : 0 < W x) (h1 : W x < 1 / 4) :
    |coord 0 (shadow h x) - coord 1 (shadow h x)| < 1 / 16 := by
  rw [abs_lt]
  rcases (part_univ h).symm ▸ mem_univ x with ⟨q, rfl⟩ | hx
  · rw [hw.wall_base] at h0 h1
    rw [shadow_base]
    constructor <;> linarith
  obtain ⟨i, -, q, rfl⟩ := mem_iUnion₂.1 hx
  have h2 := hρ.nonneg q.2
  have h3 := q.1.2.2
  rw [shadow_handle]
  fin_cases i
  · change 0 < W (handle h 0 q) at h0
    change coord 0 q.1 = 0 at h3
    rw [hw.wall_handle_zero] at h0
    constructor <;> linarith [q.1.2.1 1]
  · change W (handle h 1 q) < 1 / 4 at h1
    change coord 1 q.1 = 0 at h3
    rw [hw.wall_handle_one] at h1
    constructor <;> linarith [q.1.2.1 0]
  · change 0 < W (handle h 2 q) at h0
    change W (handle h 2 q) < 1 / 4 at h1
    rw [hw.wall_handle_two] at h0 h1
    constructor <;> linarith

/-- Near the wall the only vertex is the last one. -/
theorem IsWall.shadow_eq_vertex_two (hw : IsWall h ρ G W H)
    (hρ : TopManifold.IsCollarSqueeze Y ρ G) {x : X} (h0 : 0 < W x) (h1 : W x < 1 / 4)
    (hx : shadow h x ∈ vertices) : shadow h x = vertex 2 := by
  have h2 := hw.abs_coord_sub_lt hρ h0 h1
  obtain ⟨j, hj⟩ := mem_vertices_iff_exists.1 hx
  rw [hj] at h2 ⊢
  fin_cases j
  · norm_num [coord_vertex] at h2
  · norm_num [coord_vertex] at h2
  · rfl

/-- The surface in the fibre over the last vertex. -/
def edge (h : Space ι ≃ₜ X) : C(S, X) :=
  level h ⟨vertex 2, vertex_mem 2⟩

/-- One of the two handlebodies in the fibre over the last vertex. -/
def wing (h : Space ι ≃ₜ X) {i : Fin 3} (hi : i ≠ 2) : C(Manifold3.handlebody d, X) :=
  slice h (vertexSide hi)

/-- The surface is the boundary of both handlebodies. -/
theorem wing_comp {i : Fin 3} (hi : i ≠ 2) (p : S) : wing h hi (ι i p) = edge h p :=
  slice_apply h _ p

/-- The wall on a handlebody over the last vertex. -/
theorem IsWall.wall_wing (hw : IsWall h ρ G W H) {i : Fin 3} (hi : i ≠ 2)
    (u : Manifold3.handlebody d) :
    W (wing h hi u) = 1 / 8 + (![-1, 1, 0] : Fin 3 → ℝ) i * ρ u := by
  refine (hw.wall_handle i _).trans ?_
  show 2 * (coord 0 (vertex 2) - coord 1 (vertex 2)) + 1 / 8 + _ * ρ u = _
  rw [coord_vertex, coord_vertex, if_neg (by decide), if_neg (by decide)]
  ring

/-- Over the last vertex the neighbourhood of the wall ends in the surface. -/
theorem IsWall.push_mem_range_edge (hw : IsWall h ρ G W H)
    (hρ : TopManifold.IsCollarSqueeze Y ρ G) (hY : ∀ i, Y ⊆ range (ι i)) {x : X} (h0 : 0 < W x)
    (h1 : W x < 1 / 4) (hx : shadow h x = vertex 2) : H (1, x) ∈ range (edge h) := by
  have h2 : H (1, x) ∈ part h ∅ := hw.push_mem_part hρ hY (Or.inr h0) (Or.inr h1) (Or.inr (by
    rw [hx, coord_vertex, if_pos rfl]
    exact one_ne_zero))
  rcases h2 with ⟨q, hq⟩ | h2
  · have h3 : q.1 = ⟨vertex 2, vertex_mem 2⟩ := Subtype.ext (by
      rw [← shadow_base h q, hq, hw.shadow_push, hx])
    exact ⟨q.2, (congrArg (fun t => base h (t, q.2)) h3).symm.trans hq⟩
  · obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 h2
    exact (notMem_empty i hi).elim

/-- **A handlebody carried by a part of the boundary.** -/
theorem IsWall.isCarriedBy_wing [CompactSpace S] [T2Space X] [Nonempty S] (hw : IsWall h ρ G W H)
    (hι : ∀ i, IsEmbedding (ι i)) {i : Fin 3} (hi : i ≠ 2) {T V : Set X}
    (hT : ∀ x, x ∈ T ↔ ∃ j, shadow h x = vertex j) (hm : ∀ u, wing h hi u ∈ V)
    (hV : ∀ x ∈ V, shadow h x = vertex 2 → H (1, x) ∈ part h {i}) :
    IsCarriedBy (T ∩ V) (edge h) ⟨ι i, (hι i).continuous⟩ := by
  classical
  refine ⟨⟨wing h hi, fun u => ⟨(hT _).2 ⟨2, shadow_handle h i _⟩, hm u⟩,
    ContinuousMap.ext (wing_comp hi)⟩, ?_⟩
  obtain ⟨F, hF, hF₀, -⟩ := exists_retraction h hι i
  let r : ↥(T ∩ V) → Manifold3.handlebody d := fun x =>
    if shadow h x = vertex 2 then F (H (1, x)) else ι i (Classical.arbitrary S)
  have hs : Continuous fun x : ↥(T ∩ V) => shadow h x :=
    (continuous_shadow h).comp continuous_subtype_val
  have h1 : ContinuousOn r {x | shadow h x = vertex 2} := by
    refine (hF.comp (f := fun x : ↥(T ∩ V) => H (1, x)) (by fun_prop) fun x hx =>
      hV x x.2.2 hx).congr fun x hx => if_pos hx
  have h2 : ContinuousOn r {x | shadow h x = vertex 0 ∨ shadow h x = vertex 1} := by
    refine (continuousOn_const (c := ι i (Classical.arbitrary S))).congr fun x hx => if_neg ?_
    intro h3
    rw [mem_ofPred_eq, h3, vertex_injective.eq_iff, vertex_injective.eq_iff] at hx
    simp at hx
  refine ⟨⟨r, continuousOn_univ.1 ((h1.union_of_isClosed h2 (isClosed_eq hs continuous_const)
    ((isClosed_eq hs continuous_const).union (isClosed_eq hs continuous_const))).mono
      fun x _ => ?_)⟩, fun p hp => ?_⟩
  · obtain ⟨j, hj⟩ := (hT x).1 x.2.1
    fin_cases j
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hj)
    · exact Or.inl hj
  · show r ⟨edge h p, hp⟩ = ι i p
    refine (if_pos (shadow_base h _)).trans ?_
    rw [show H (1, edge h p) = edge h p from hw.push_base 1 _]
    exact hF₀ _

/-! ### The third handlebody -/

/-- The median of the triangle from the last vertex to the middle of the opposite side. -/
def median : C(I, triangle) where
  toFun s := ⟨⟨1 - s, s / 2⟩, fun i => by
    have h0 := s.2.1
    have h1 := s.2.2
    fin_cases i
    · show 0 ≤ 1 - (1 - (s : ℝ)) - s / 2
      linarith
    · show 0 ≤ (s : ℝ) / 2
      linarith
    · show 0 ≤ 1 - (s : ℝ)
      linarith⟩
  continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
    Continuous fun s : I => (1 - (s : ℝ), (s : ℝ) / 2))).subtype_mk _

/-- The points of the median have equal barycentric coordinates for the other two vertices. -/
theorem coord_median (s : I) : coord 0 (median s) = coord 1 (median s) := by
  show 1 - (1 - (s : ℝ)) - s / 2 = s / 2
  ring

/-- The median starts at the last vertex. -/
theorem median_zero : median 0 = ⟨vertex 2, vertex_mem 2⟩ := Subtype.ext (by
  refine Complex.ext ?_ ?_
  · show 1 - (0 : ℝ) = (1 : ℂ).re
    simp
  · show (0 : ℝ) / 2 = (1 : ℂ).im
    simp)

/-- The median ends on the opposite side. -/
theorem median_one_mem : (median 1 : ℂ) ∈ side 2 := ⟨(median 1).2, sub_self 1⟩

/-- **The classes of the surface which extend over the wall** are those which extend over the last
handlebody. -/
theorem IsWall.range_map_wall [CompactSpace S] [T2Space X] [Nonempty S] (hw : IsWall h ρ G W H)
    (hι : ∀ i, IsEmbedding (ι i)) {V : Set X} (hm : ∀ s p, base h (median s, p) ∈ V)
    (hmu : ∀ u, handle h 2 (⟨median 1, median_one_mem⟩, u) ∈ V)
    (hV : ∀ x ∈ V, H (1, x) ∈ part h {2}) {k : C(S, V)} (hk : ∀ p, (k p : X) = edge h p) :
    LinearMap.range (singularCohomologyB.map ℝ ℝ 1 k) =
      LinearMap.range (singularCohomologyB.map ℝ ℝ 1
        (⟨ι 2, (hι 2).continuous⟩ : C(S, Manifold3.handlebody d))) := by
  refine le_antisymm ?_ ?_
  · let g : C(Manifold3.handlebody d, V) := ⟨fun u => ⟨_, hmu u⟩, by fun_prop⟩
    have hg : k.Homotopic (g.comp ⟨ι 2, (hι 2).continuous⟩) :=
      ⟨{ toFun := fun z => ⟨base h (median z.1, z.2), hm z.1 z.2⟩
         continuous_toFun := by fun_prop
         map_zero_left := fun p => Subtype.ext ((congrArg (fun t => base h (t, p))
          median_zero).trans (hk p).symm)
         map_one_left := fun p => Subtype.ext (base_eq_handle h 2 ⟨median 1, median_one_mem⟩ p) }⟩
    rw [singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1 hg, singularCohomologyB.map_comp]
    exact LinearMap.range_comp_le_range _ _
  · obtain ⟨F, hF, hF₀, -⟩ := exists_retraction h hι 2
    let r : C(V, Manifold3.handlebody d) := ⟨fun x => F (H (1, x)),
      hF.comp_continuous (by fun_prop) fun x => hV x x.2⟩
    rw [show (⟨ι 2, (hι 2).continuous⟩ : C(S, Manifold3.handlebody d)) = r.comp k from
      ContinuousMap.ext fun p => by
        show ι 2 p = F (H (1, k p))
        rw [hk, show H (1, edge h p) = edge h p from hw.push_base 1 _]
        exact (hF₀ (⟨vertex 2, vertex_mem 2⟩, p)).symm, singularCohomologyB.map_comp]
    exact LinearMap.range_comp_le_range _ _

end FloerAnalysis.TripleManifold
