/-
The cells of the surface of a combinatorial map.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Medial
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Surface
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Triangle
import Canon.Lemmas.FockGoncharov.Cycles

/-!
# The cells of a glued surface

The surface of a combinatorial map is glued from one triangle for every dart.  A few continuous
functions tell its points apart, so it is a compact Hausdorff space, and the points of the triangles
that are glued to each other are found.

## Main results

* `FurtherTheory.MapSurface.point_eq_point_iff`: when two points are glued.
* `FurtherTheory.MapSurface.closure_openFace`: the closed faces.
* `FurtherTheory.MapSurface.mem_closure_whitePart`: the white faces of a medial map are dense off
  the shaded ones.
-/

open Equiv Equiv.Perm FockGoncharov Set Topology

namespace FurtherTheory.MapSurface

variable {Dart Vertex Edge Face : Type*} [Finite Dart] (P : CombinatorialMapB Dart Vertex Edge Face)

/-- A function at one place depends continuously on its value there. -/
private theorem continuous_single_comp {X ι : Type*} [TopologicalSpace X] [DecidableEq ι] (i : ι)
    {f : X → ℝ} (hf : Continuous f) : Continuous fun x => (Pi.single i (f x) : ι → ℝ) :=
  (continuous_single (A := fun _ => ℝ) i).comp hf

open Classical in
/-- Functions that tell the points of the surface apart: the coordinates at the vertices and at the
centres of the faces, functions that do not vanish inside the edges and inside the sides to the
centres, and those that do not vanish inside the triangles. -/
noncomputable def weight (p : (_ : Dart) × stdSimplex ℝ (Fin 3)) :
    (Vertex → ℝ) × (Face → ℝ) × (Dart → ℝ) × (Dart → ℝ) × (Dart → ℝ) :=
  (Pi.single (P.vert p.1) (p.2 0) + Pi.single (P.vert (P.flip p.1)) (p.2 1),
    Pi.single (P.face p.1) (p.2 2),
    Pi.single p.1 (p.2 0 ^ 2 * p.2 1) + Pi.single (P.flip p.1) (p.2 1 ^ 2 * p.2 0),
    Pi.single p.1 (p.2 1 * p.2 2) + Pi.single (P.flip (P.rot p.1)) (p.2 0 * p.2 2),
    Pi.single p.1 (p.2 0 * p.2 1 * p.2 2))

/-- These functions are continuous. -/
theorem continuous_weight : Continuous (weight P) := by
  classical
  have h (i : Fin 3) : Continuous fun x : stdSimplex ℝ (Fin 3) => x i :=
    (continuous_apply i).comp continuous_subtype_val
  exact continuous_sigma fun d => .prodMk (.add (continuous_single_comp (P.vert d) (h 0))
      (continuous_single_comp (P.vert (P.flip d)) (h 1)))
    (.prodMk (continuous_single_comp (P.face d) (h 2)) (.prodMk
      (.add (continuous_single_comp d (((h 0).pow 2).mul (h 1)))
        (continuous_single_comp (P.flip d) (((h 1).pow 2).mul (h 0))))
      (.prodMk (.add (continuous_single_comp d ((h 1).mul (h 2)))
        (continuous_single_comp (P.flip (P.rot d)) ((h 0).mul (h 2))))
        (continuous_single_comp d (((h 0).mul (h 1)).mul (h 2))))))

/-- These functions respect the gluing. -/
theorem Glued.weight_eq {p q : (_ : Dart) × stdSimplex ℝ (Fin 3)} (h : Glued P p q) :
    weight P p = weight P q := by
  obtain ⟨d, x⟩ := p
  obtain ⟨d', y⟩ := q
  obtain ⟨hy, ⟨hx, rfl⟩ | ⟨hx, rfl⟩⟩ := h
  all_goals
    dsimp only at hy hx
    have h0 : y 0 = x 1 := hy 0
    have h1 : y 1 = x 0 := hy 1
    have h2 : y 2 = x 2 := hy 2
  · simp [weight, P.flip_flip, h0, h1, h2, hx, add_comm]
  · have hv : P.vert (P.flip d) = P.vert ((P.rot⁻¹ * P.flip) d) :=
      (P.vert_eq_iff _ _).2 ⟨-1, by simp⟩
    have hf : P.face d = P.face ((P.rot⁻¹ * P.flip) d) := (P.face_eq_iff _ _).2 ⟨1, by simp⟩
    have hd : P.flip (P.rot ((P.rot⁻¹ * P.flip) d)) = d := by simp [P.flip_flip]
    simp only [weight, h0, h1, h2, hx, hd, ← hv, ← hf]
    simp

variable {P} {d d' : Dart} {x y : stdSimplex ℝ (Fin 3)}

/-- Functions that do not vanish at one place only. -/
private theorem eq_of_single_eq {ι : Type*} [DecidableEq ι] {i j : ι} {r s : ℝ} (hr : r ≠ 0)
    (h : (Pi.single i r : ι → ℝ) = Pi.single j s) : i = j := by
  by_contra hij
  have := congrFun h i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
  exact hr this

/-- Two positive lengths are found from their sum and two cubic forms. -/
private theorem eq_of_cubic_eq {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = a' + b')
    (h₁ : a ^ 2 * b = a' ^ 2 * b') (h₂ : b ^ 2 * a = b' ^ 2 * a') : a = a' ∧ b = b' := by
  have h : a * b = a' * b' := mul_right_cancel₀ (add_pos ha hb).ne' (by
    linear_combination h₁ + h₂ - a' * b' * hsum)
  exact ⟨mul_right_cancel₀ (mul_pos ha hb).ne' (by linear_combination h₁ - a' * h),
    mul_right_cancel₀ (mul_pos ha hb).ne' (by linear_combination h₂ - b' * h)⟩

/-- The points that the functions do not tell apart. -/
theorem glued_of_weight_eq (h : weight P ⟨d, x⟩ = weight P ⟨d', y⟩) : (d = d' ∧ x = y) ∨
    (x 2 = 1 ∧ y 2 = 1 ∧ P.face d = P.face d') ∨
    (∃ v, (x 0 = 1 ∧ P.vert d = v ∨ x 1 = 1 ∧ P.vert (P.flip d) = v) ∧
      (y 0 = 1 ∧ P.vert d' = v ∨ y 1 = 1 ∧ P.vert (P.flip d') = v)) ∨
    ((∀ i, y i = x (swap 0 1 i)) ∧ (x 2 = 0 ∧ d' = P.flip d ∨
      x 0 = 0 ∧ d' = (P.rot⁻¹ * P.flip) d ∨ y 0 = 0 ∧ d = (P.rot⁻¹ * P.flip) d')) := by
  classical
  simp only [weight, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hx := sum_coord x
  have hy := sum_coord y
  -- the coordinates at the centre agree
  have h22 : x 2 = y 2 := by
    by_cases h : x 2 = 0
    · rw [h, Pi.single_zero, eq_comm, Pi.single_eq_zero_iff] at h2
      rw [h, h2]
    · have := eq_of_single_eq h h2
      rw [this] at h2
      exact Pi.single_injective _ h2
  by_cases hin : x 0 ≠ 0 ∧ x 1 ≠ 0
  · -- inside an edge or a triangle
    have hx0 := (stdSimplex.zero_le x 0).lt_of_ne' hin.1
    have hx1 := (stdSimplex.zero_le x 1).lt_of_ne' hin.2
    have hne := P.flip_ne
    have h6 := congrFun h3 d
    have h7 := congrFun h3 (P.flip d)
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (hne d),
      Pi.single_eq_of_ne (hne d).symm, add_zero, zero_add] at h6 h7
    have h8 : d' = d ∨ P.flip d' = d := by
      by_contra hn
      push Not at hn
      rw [Pi.single_eq_of_ne hn.1.symm, Pi.single_eq_of_ne hn.2.symm, add_zero] at h6
      exact (by positivity : x 0 ^ 2 * x 1 ≠ 0) h6
    rcases h8 with rfl | rfl
    · simp only [Pi.single_eq_same, Pi.single_eq_of_ne (hne d'), Pi.single_eq_of_ne (hne d').symm,
        add_zero, zero_add] at h6 h7
      obtain ⟨h0, h1⟩ := eq_of_cubic_eq hx0 hx1 (by linarith) h6 h7
      exact .inl ⟨rfl, simplex_ext h0 h1⟩
    · simp only [P.flip_flip, Pi.single_eq_same, Pi.single_eq_of_ne (hne d'),
        Pi.single_eq_of_ne (hne d').symm, add_zero, zero_add] at h6 h7
      obtain ⟨h0, h1⟩ := eq_of_cubic_eq hx0 hx1 (by linarith) h6 h7
      have h9 := congrFun h5 (P.flip d')
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (hne d'), mul_eq_zero] at h9
      exact .inr (.inr (.inr ⟨forall_swap_iff.2 ⟨h1.symm, h0.symm, h22.symm⟩,
        .inl ⟨h9.resolve_left (by positivity), (P.flip_flip _).symm⟩⟩))
  -- on a side to the centre
  have hx01 : x 0 = 0 ∨ x 1 = 0 := by tauto
  have hy01 : y 0 = 0 ∨ y 1 = 0 := by
    have h6 : x 0 ^ 2 * x 1 = 0 ∧ x 1 ^ 2 * x 0 = 0 := by rcases hx01 with h | h <;> simp [h]
    have h7 := congrFun h3 d'
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (P.flip_ne d').symm, h6.1, h6.2,
      Pi.single_zero, Pi.zero_apply, add_zero] at h7
    exact (mul_eq_zero.1 h7.symm).imp_left fun h => by simpa using h
  by_cases hc : x 2 = 1
  · -- the centre
    refine .inr (.inl ⟨hc, h22 ▸ hc, eq_of_single_eq (by rw [hc]; exact one_ne_zero) h2⟩)
  by_cases h0 : x 2 = 0
  · -- a vertex
    have h6 : ∀ (z : stdSimplex ℝ (Fin 3)) (e : Dart), z 2 = 0 → z 0 = 0 ∨ z 1 = 0 →
        ∃ v, (z 0 = 1 ∧ P.vert e = v ∨ z 1 = 1 ∧ P.vert (P.flip e) = v) ∧
          Pi.single (P.vert e) (z 0) + Pi.single (P.vert (P.flip e)) (z 1) =
            (Pi.single v 1 : Vertex → ℝ) := fun z e h2 h => by
      have hz := sum_coord z
      rcases h with h | h
      · have h1 : z 1 = 1 := by linarith
        exact ⟨_, .inr ⟨h1, rfl⟩, by rw [h, h1, Pi.single_zero, zero_add]⟩
      · have h1 : z 0 = 1 := by linarith
        exact ⟨_, .inl ⟨h1, rfl⟩, by rw [h, h1, Pi.single_zero, add_zero]⟩
    obtain ⟨v, hv, hv'⟩ := h6 x d h0 hx01
    obtain ⟨w, hw, hw'⟩ := h6 y d' (h22 ▸ h0) hy01
    obtain rfl := eq_of_single_eq one_ne_zero (hv'.symm.trans (h1.trans hw'))
    exact .inr (.inr (.inl ⟨v, hv, hw⟩))
  -- inside a side to the centre
  have hz : x 0 + x 1 ≠ 0 := fun h => hc (by linarith)
  rcases hx01 with hx0 | hx0 <;> rcases hy01 with hy0 | hy0 <;>
    simp only [hx0, hy0, zero_mul, Pi.single_zero, zero_add, add_zero] at h4 hx hy hz
  · have h01 : x 1 = y 1 := by linarith
    exact .inl ⟨eq_of_single_eq (mul_ne_zero hz h0) h4, simplex_ext (hx0.trans hy0.symm) h01⟩
  · have h01 : x 1 = y 0 := by linarith
    have := eq_of_single_eq (mul_ne_zero hz h0) h4
    exact .inr (.inr (.inr ⟨forall_swap_iff.2 ⟨h01.symm, hy0.trans hx0.symm, h22.symm⟩,
      .inr (.inl ⟨hx0, by simp [this, P.flip_flip]⟩)⟩))
  · have h01 : x 0 = y 1 := by linarith
    have := eq_of_single_eq (mul_ne_zero hz h0) h4
    exact .inr (.inr (.inr ⟨forall_swap_iff.2 ⟨hy0.trans hx0.symm, h01.symm, h22.symm⟩,
      .inr (.inr ⟨hy0, by simp [← this, P.flip_flip]⟩)⟩))
  · have h01 : x 0 = y 0 := by linarith
    have := eq_of_single_eq (mul_ne_zero hz h0) h4
    exact .inl ⟨P.rot.injective (P.flip.injective this), simplex_ext h01 (hx0.trans hy0.symm)⟩

/-- A point of the surface lies in a triangle. -/
theorem exists_point_eq (b : Surface P) : ∃ d x, point P d x = b := by
  obtain ⟨⟨d, x⟩, rfl⟩ := Quot.exists_rep b
  exact ⟨d, x, rfl⟩

variable (P) in
/-- Triangles are glued along their edges. -/
theorem point_flip (hx : x 2 = 0) (hy : ∀ i, y i = x (swap 0 1 i)) :
    point P d x = point P (P.flip d) y :=
  Quot.sound ⟨hy, .inl ⟨hx, rfl⟩⟩

variable (P) in
/-- Triangles of one face are glued along the sides to the centre. -/
theorem point_next (hx : x 0 = 0) (hy : ∀ i, y i = x (swap 0 1 i)) :
    point P d x = point P ((P.rot⁻¹ * P.flip) d) y :=
  Quot.sound ⟨hy, .inr ⟨hx, rfl⟩⟩

/-- A point with the first coordinate one is the start of the dart. -/
theorem point_eq_corner (hx : x 0 = 1) : point P d x = corner P d := by
  have h := sum_coord x
  have h1 := stdSimplex.zero_le x 1
  have h2 := stdSimplex.zero_le x 2
  exact congrArg (point P d) (simplex_ext (by simp [hx]) (by simp; linarith))

/-- A point with the second coordinate one is the end of the dart. -/
theorem point_eq_corner_flip (hx : x 1 = 1) : point P d x = corner P (P.flip d) := by
  have h := sum_coord x
  have h0 := stdSimplex.zero_le x 0
  have h2 := stdSimplex.zero_le x 2
  exact point_flip P (by linarith) (forall_swap_iff.2
    ⟨by simp [hx], by simp; linarith, by simp; linarith⟩)

variable (P) in
/-- The starts of two darts at one vertex are the same point. -/
theorem corner_eq_corner (h : P.vert d = P.vert d') : corner P d = corner P d' := by
  refine apply_eq_of_sameCycle (fun d => ?_) ((P.vert_eq_iff _ _).1 h)
  have h1 := point_eq_corner_flip (P := P) (d := P.flip (P.rot d)) (x := stdSimplex.vertex 1)
    (by simp)
  rw [P.flip_flip] at h1
  have h2 := point_next P (d := P.flip (P.rot d)) (x := stdSimplex.vertex 1)
    (y := stdSimplex.vertex 0) (by simp) (forall_swap_iff.2 ⟨by simp, by simp, by simp⟩)
  rw [mul_apply, P.flip_flip] at h2
  exact h1.symm.trans (h2.trans (by simp [corner]))

/-- **The points that are glued**: two centres of one face, two corners at one vertex, points of an
edge in its two triangles, and points of a side to the centre in two triangles that follow each
other. -/
theorem point_eq_point_iff : point P d x = point P d' y ↔ (d = d' ∧ x = y) ∨
    (x 2 = 1 ∧ y 2 = 1 ∧ P.face d = P.face d') ∨
    (∃ v, (x 0 = 1 ∧ P.vert d = v ∨ x 1 = 1 ∧ P.vert (P.flip d) = v) ∧
      (y 0 = 1 ∧ P.vert d' = v ∨ y 1 = 1 ∧ P.vert (P.flip d') = v)) ∨
    ((∀ i, y i = x (swap 0 1 i)) ∧ (x 2 = 0 ∧ d' = P.flip d ∨
      x 0 = 0 ∧ d' = (P.rot⁻¹ * P.flip) d ∨ y 0 = 0 ∧ d = (P.rot⁻¹ * P.flip) d')) := by
  constructor
  · exact fun h => glued_of_weight_eq (congrArg (Quot.lift (weight P) fun _ _ h => h.weight_eq) h)
  · rintro (⟨rfl, rfl⟩ | ⟨hx, hy, h⟩ | ⟨v, hx, hy⟩ | ⟨h, ⟨h2, rfl⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩⟩)
    · rfl
    · have hc (x : stdSimplex ℝ (Fin 3)) (hx : x 2 = 1) : x 0 = 0 ∧ x 1 = 0 := by
        have h := sum_coord x
        have h0 := stdSimplex.zero_le x 0
        have h1 := stdSimplex.zero_le x 1
        constructor <;> linarith
      obtain rfl : x = y := simplex_ext ((hc x hx).1.trans (hc y hy).1.symm)
        ((hc x hx).2.trans (hc y hy).2.symm)
      refine apply_eq_of_sameCycle (f := fun d => point P d x) (fun d => ?_)
        ((P.face_eq_iff _ _).1 h)
      exact (point_next P (hc x hx).1 (forall_swap_iff.2 ⟨(hc x hx).1.trans (hc x hx).2.symm,
        (hc x hx).2.trans (hc x hx).1.symm, rfl⟩)).symm
    · have h (d : Dart) (x : stdSimplex ℝ (Fin 3))
          (hx : x 0 = 1 ∧ P.vert d = v ∨ x 1 = 1 ∧ P.vert (P.flip d) = v) :
          ∃ e, P.vert e = v ∧ point P d x = corner P e :=
        hx.elim (fun h => ⟨_, h.2, point_eq_corner h.1⟩) fun h => ⟨_, h.2, point_eq_corner_flip h.1⟩
      obtain ⟨e, he, h₁⟩ := h d x hx
      obtain ⟨e', he', h₂⟩ := h d' y hy
      rw [h₁, h₂, corner_eq_corner P (he.trans he'.symm)]
    · exact point_flip P h2 h
    · exact point_next P h0 h
    · exact (point_next P h0 fun i => by simp [h]).symm

variable (P)

/-- The surface is compact. -/
instance : CompactSpace (Surface P) := inferInstanceAs (CompactSpace (Quot (Glued P)))

/-- The surface is a Hausdorff space. -/
instance : T2Space (Surface P) := by
  refine .of_injective_continuous (f := Quot.lift (weight P) fun _ _ h => h.weight_eq) ?_
    (continuous_quot_lift _ (continuous_weight P))
  intro b b' h
  obtain ⟨d, x, rfl⟩ := exists_point_eq b
  obtain ⟨d', y, rfl⟩ := exists_point_eq b'
  exact point_eq_point_iff.2 (glued_of_weight_eq h)

/-- The points of a triangle depend continuously on their coordinates. -/
theorem continuous_point (d : Dart) : Continuous (point P d) :=
  continuous_quot_mk.comp (continuous_sigmaMk (σ := fun _ => stdSimplex ℝ (Fin 3)))

/-- A vertex as a point of the surface. -/
noncomputable def vertex (v : Vertex) : Surface P := corner P (Function.surjInv P.vert_surjective v)

/-- The vertex at which a dart starts. -/
theorem vertex_vert (d : Dart) : vertex P (P.vert d) = corner P d :=
  corner_eq_corner P (Function.surjInv_eq P.vert_surjective _)

/-- The vertices are the starts of the darts. -/
theorem range_vertex : range (vertex P) = range (corner P) :=
  (P.vert_surjective.range_comp _).symm.trans (congrArg range (funext (vertex_vert P)))

variable {P} in
/-- The points of a triangle that are vertices. -/
theorem point_eq_vertex_iff {v : Vertex} : point P d x = vertex P v ↔
    x 0 = 1 ∧ P.vert d = v ∨ x 1 = 1 ∧ P.vert (P.flip d) = v := by
  obtain ⟨e, rfl⟩ := P.vert_surjective v
  rw [vertex_vert]
  constructor
  · intro h
    rcases point_eq_point_iff.1 h with ⟨rfl, rfl⟩ | ⟨-, h, -⟩ | ⟨v, hv, hv'⟩ | ⟨h, h'⟩
    · simp
    · simp at h
    · obtain rfl : P.vert e = v := by simpa using hv'
      exact hv
    · have h1 : x 1 = 1 := by simpa using (h 0).symm
      have h0 : x 0 ≠ 1 := fun h0 => by linarith [sum_coord x, stdSimplex.zero_le x 2]
      rcases h' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h', -⟩
      · exact .inr ⟨h1, rfl⟩
      · exact .inr ⟨h1, (P.vert_eq_iff _ _).2 ⟨-1, by simp⟩⟩
      · simp at h'
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · rw [point_eq_corner h, corner_eq_corner P h']
    · rw [point_eq_corner_flip h, corner_eq_corner P h']

/-- Different vertices are different points. -/
theorem vertex_injective : Function.Injective (vertex P) := by
  intro v w h
  obtain ⟨d, rfl⟩ := P.vert_surjective v
  rw [vertex_vert] at h
  simpa using point_eq_vertex_iff.1 h

/-- The height of a point of the surface in each face: the coordinate at the centre. -/
noncomputable def height : Surface P → Face → ℝ := fun b =>
  (Quot.lift (weight P) (fun _ _ h => h.weight_eq) b).2.1

/-- The height is continuous. -/
theorem continuous_height : Continuous (height P) :=
  (continuous_quot_lift _ (continuous_weight P)).snd.fst

open Classical in
variable {P} in
/-- The height of a point of a triangle. -/
theorem height_point : height P (point P d x) = Pi.single (P.face d) (x 2) := rfl

/-- The points of positive height in a face form its interior. -/
theorem mem_openFace_iff {b : Surface P} {F : Face} : b ∈ openFace P F ↔ 0 < height P b F := by
  classical
  obtain ⟨d, x, rfl⟩ := exists_point_eq b
  constructor
  · rintro ⟨d', y, rfl, hy, h⟩
    rw [← h, height_point, Pi.single_eq_same]
    exact hy
  · intro h
    rw [height_point] at h
    by_cases hF : P.face d = F
    · rw [hF, Pi.single_eq_same] at h
      exact ⟨d, x, hF, h, rfl⟩
    · rw [Pi.single_eq_of_ne (Ne.symm hF)] at h
      exact h.false.elim

/-- Open faces are open. -/
theorem isOpen_openFace (F : Face) : IsOpen (openFace P F) := by
  rw [show openFace P F = {b | 0 < height P b F} from ext fun b => mem_openFace_iff P]
  exact isOpen_lt continuous_const ((continuous_apply F).comp (continuous_height P))

/-- Different open faces are disjoint. -/
theorem disjoint_openFace {F F' : Face} (h : F ≠ F') : Disjoint (openFace P F) (openFace P F') := by
  classical
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨d, x, rfl, -, rfl⟩ h'
  rw [mem_openFace_iff, height_point, Pi.single_eq_of_ne h.symm] at h'
  exact h'.false

/-- A vertex is in no open face. -/
theorem vertex_notMem_openFace (v : Vertex) (F : Face) : vertex P v ∉ openFace P F := by
  classical
  rw [mem_openFace_iff, vertex, corner, height_point]
  simp

/-- Open faces are connected. -/
theorem isConnected_openFace (F : Face) : IsConnected (openFace P F) := by
  obtain ⟨d, rfl⟩ := P.face_surjective F
  have hmem (e : Dart) (he : P.face e = P.face d) :
      point P e (stdSimplex.vertex 2) = point P d (stdSimplex.vertex 2) :=
    point_eq_point_iff.2 (.inr (.inl ⟨by simp, by simp, he⟩))
  refine ⟨⟨_, d, stdSimplex.vertex 2, rfl, by simp, rfl⟩, isPreconnected_of_forall
    (point P d (stdSimplex.vertex 2)) ?_⟩
  rintro _ ⟨e, x, he, hx, rfl⟩
  obtain ⟨γ, hγ, h0, h1, h⟩ := exists_segment x
  refine ⟨range (point P e ∘ γ), ?_, ⟨1, by simp [h1, hmem e he]⟩, ⟨0, by simp [h0]⟩,
    isPreconnected_range ((continuous_point P e).comp hγ)⟩
  rintro _ ⟨t, rfl⟩
  refine ⟨e, γ t, he, ?_, rfl⟩
  rw [h]
  rcases t.2.2.eq_or_lt with ht | ht
  · simp [ht]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht) hx) t.2.1

/-- The closed face consists of all points of its triangles. -/
theorem closure_openFace (F : Face) :
    closure (openFace P F) = {b | ∃ d x, P.face d = F ∧ point P d x = b} := by
  apply subset_antisymm
  · refine closure_minimal (fun b ⟨d, x, hd, _, h⟩ => ⟨d, x, hd, h⟩) ?_
    have : {b | ∃ d x, P.face d = F ∧ point P d x = b} =
        ⋃ d ∈ {d | P.face d = F}, range (point P d) := by
      ext b
      simp only [mem_iUnion, mem_range]
      exact exists_congr fun d => exists_and_left.trans exists_prop.symm
    rw [this]
    exact (toFinite _).isClosed_biUnion fun d _ => (isCompact_range (continuous_point P d)).isClosed
  · rintro _ ⟨d, x, hd, rfl⟩
    obtain ⟨γ, hγ, h0, -, h⟩ := exists_segment x
    have h0' : (0 : unitInterval) ∈ closure (Ioi (0 : unitInterval)) := by
      rw [closure_Ioi' ⟨1, zero_lt_one⟩]
      exact self_mem_Ici
    have := image_closure_subset_closure_image ((continuous_point P d).comp hγ)
      (mem_image_of_mem _ h0')
    rw [Function.comp_apply, h0] at this
    refine closure_mono ?_ this
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨d, γ t, hd, ?_, rfl⟩
    rw [h]
    have : (0 : ℝ) < t := ht
    nlinarith [t.2.2, stdSimplex.zero_le x 2]

/-- A face reaches a vertex only at a corner. -/
theorem vertex_mem_closure_iff {v : Vertex} {F : Face} :
    vertex P v ∈ closure (openFace P F) ↔ ∃ d, P.vert d = v ∧ P.face d = F := by
  rw [closure_openFace]
  constructor
  · rintro ⟨d, x, rfl, h⟩
    rcases point_eq_vertex_iff.1 h with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨d, h, rfl⟩
    · exact ⟨(P.rot⁻¹ * P.flip) d, ((P.vert_eq_iff _ _).2 ⟨1, by simp⟩).trans h,
        (P.face_eq_iff _ _).2 ⟨-1, by simp⟩⟩
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨d, _, rfl, (vertex_vert P d).symm⟩

/-- The shaded part consists of the vertices and the open shaded faces. -/
theorem shadedPart_eq {White Shaded : Type*}
    (P : CombinatorialMapB Dart Vertex Edge (White ⊕ Shaded)) :
    shadedPart P = range (vertex P) ∪ ⋃ F, openFace P (.inr F) := by
  rw [range_vertex, shadedPart]

/-- Near every point outside the open shaded faces of a medial map there are white faces. -/
theorem mem_closure_whitePart {IdealEdge ShadedFace IdealVertex WhiteFace : Type*}
    [Finite IdealEdge] {Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace}
    {b : Surface (medialMap Q)} (hb : b ∉ ⋃ F, openFace (medialMap Q) (.inr F)) :
    b ∈ closure (whitePart (medialMap Q)) := by
  have h (d : IdealEdge) (x) :
      point (medialMap Q) (d, true) x ∈ closure (whitePart (medialMap Q)) :=
    closure_mono (subset_iUnion (fun W => openFace (medialMap Q) (.inl W)) (Q.face d))
      ((closure_openFace _ _).ge ⟨(d, true), x, rfl, rfl⟩)
  obtain ⟨⟨d, _ | _⟩, x, rfl⟩ := exists_point_eq b
  · obtain ⟨y, hy⟩ := exists_swap x
    rw [point_flip _ ?_ hy]
    · exact h d y
    · by_contra hx
      exact hb (mem_iUnion.2 ⟨Q.vert d, _, x, rfl, (stdSimplex.zero_le x 2).lt_of_ne' hx, rfl⟩)
  · exact h d x

end FurtherTheory.MapSurface
