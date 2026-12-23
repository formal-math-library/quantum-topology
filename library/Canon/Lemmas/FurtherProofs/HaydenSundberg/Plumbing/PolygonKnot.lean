/-
The polygon of the plumbing model is its knot.
-/
import Canon.Lemmas.Knot.PolygonChain.Isotopy
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Closed
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.LegTurn
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.ModelPolygon
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Place
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.Tubes

/-!
# The polygon of the plumbing model is its knot

The knot of the plumbing model consists of four legs, which turn about the axis, and of straight
edges.  At its place in space the polygon has the same straight edges, and its legs make the turn in
straight quarter turns, so a homeomorphism of space carries the polygon to the knot.

## Main results

* `exists_homeomorph_modelPolygon`: the homeomorphism.
-/

open Set Function Knot.PolygonChain

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- The four legs, turned by `a`. -/
private def legs (a : ℝ → ℂ) : Set (ℂ × ℝ) :=
  {p | p.2 ∈ Icc (0 : ℝ) 3 ∧ ∃ c : ℂ, |c.re| = 2 ∧ |c.im| = 1 ∧ p.1 = a p.2 * c}

/-- The straight edges of the knot. -/
private def straightEdges : Set (ℂ × ℝ) :=
  {p | (p.2 = 3 ∧ |p.1.im| = 1 ∧ |p.1.re| ≤ 2) ∨
    (p.2 = 0 ∧ |p.1.im| = 1 ∧ 1 ≤ |p.1.re| ∧ |p.1.re| ≤ 2) ∨
    (p.2 = 2 ∧ |p.1.re| = 1 ∧ |p.1.im| ≤ 4) ∨
    (p.2 = 0 ∧ |p.1.re| = 1 ∧ 1 ≤ |p.1.im| ∧ |p.1.im| ≤ 4) ∨
    (p.2 ∈ Icc (0 : ℝ) 2 ∧ |p.1.re| = 1 ∧ |p.1.im| = 4)}

/-- The edges of the first rectangle. -/
private theorem firstDepth_eq_zero_iff {p : ℂ × ℝ} : firstDepth p = 0 ↔
    p.2 ∈ Icc (0 : ℝ) 3 ∧ |(firstCoord p).re| ≤ 2 ∧
      (p.2 = 0 ∨ p.2 = 3 ∨ |(firstCoord p).re| = 2) := by
  refine ⟨fun h => ?_, fun ⟨hz, hr, h⟩ => ?_⟩
  · have h1 : firstDepth p ≤ p.2 * (3 - p.2) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : firstDepth p ≤ 2 - |(firstCoord p).re| := min_le_right _ _
    rw [h] at h1 h2
    exact ⟨⟨by nlinarith, by nlinarith⟩, by linarith, firstDepth_eq_zero h⟩
  · have h0 : 0 ≤ min (p.2 * (3 - p.2)) (3 / 4) :=
      le_min (mul_nonneg hz.1 (sub_nonneg.2 hz.2)) (by norm_num)
    have h1 : 0 ≤ 2 - |(firstCoord p).re| := by linarith
    rcases h with h | h | h
    · rw [firstDepth, h, zero_mul, min_eq_left (by norm_num : (0 : ℝ) ≤ 3 / 4), min_eq_left h1]
    · rw [firstDepth, h, sub_self, mul_zero, min_eq_left (by norm_num : (0 : ℝ) ≤ 3 / 4),
        min_eq_left h1]
    · rw [firstDepth, h, sub_self, min_eq_right h0]

/-- The edges of the second rectangle. -/
private theorem secondDepth_eq_zero_iff {p : ℂ × ℝ} : secondDepth p = 0 ↔
    p.2 ∈ Icc (0 : ℝ) 2 ∧ |p.1.im| ≤ 4 ∧ (p.2 = 0 ∨ p.2 = 2 ∨ |p.1.im| = 4) := by
  refine ⟨fun h => ?_, fun ⟨hz, hr, h⟩ => ?_⟩
  · have h1 : secondDepth p ≤ p.2 * (2 - p.2) := min_le_left _ _
    have h2 : secondDepth p ≤ 4 - |p.1.im| := min_le_right _ _
    rw [h] at h1 h2
    exact ⟨⟨by nlinarith, by nlinarith⟩, by linarith, secondDepth_eq_zero h⟩
  · have h0 : 0 ≤ p.2 * (2 - p.2) := mul_nonneg hz.1 (sub_nonneg.2 hz.2)
    have h1 : 0 ≤ 4 - |p.1.im| := by linarith
    rcases h with h | h | h
    · rw [secondDepth, h, zero_mul, min_eq_left h1]
    · rw [secondDepth, h, sub_self, mul_zero, min_eq_left h1]
    · rw [secondDepth, h, sub_self, min_eq_right h0]

/-- **The pieces of the knot.** -/
private theorem knot_eq : knot = legs (fun z => turn z) ∪ straightEdges := by
  ext p
  constructor
  · rintro (⟨h, him, h0⟩ | ⟨h, hre, h0⟩)
    · obtain ⟨hz, hr, h | h | h⟩ := firstDepth_eq_zero_iff.1 h
      · rw [firstCoord_of_le (by rw [h]; norm_num)] at him hr
        exact .inr (.inr (.inl ⟨h, him, h0 h, hr⟩))
      · rw [firstCoord_of_ge (by rw [h]; norm_num)] at him hr
        exact .inr (.inl ⟨h, him, hr⟩)
      · exact .inl ⟨hz, firstCoord p, h, him, (turn_mul_firstCoord p).symm⟩
    · obtain ⟨hz, hr, h | h | h⟩ := secondDepth_eq_zero_iff.1 h
      · exact .inr (.inr (.inr (.inr (.inl ⟨h, hre, h0 h, hr⟩))))
      · exact .inr (.inr (.inr (.inl ⟨h, hre, hr⟩)))
      · exact .inr (.inr (.inr (.inr (.inr ⟨hz, hre, h⟩))))
  · rintro (⟨hz, c, hre, him, h⟩ | ⟨h, him, hr⟩ | ⟨h, him, h1, hr⟩ | ⟨h, hre, hr⟩ |
      ⟨h, hre, h1, hr⟩ | ⟨hz, hre, him⟩)
    · have hc : firstCoord p = c := by
        rw [← Prod.mk.eta (p := p), h, firstCoord_turn_mul]
      refine .inl ⟨firstDepth_eq_zero_iff.2 ⟨hz, ?_, .inr (.inr ?_)⟩, ?_, fun h0 => ?_⟩
      · rw [hc, hre]
      · rw [hc, hre]
      · rw [hc, him]
      · rw [← firstCoord_of_le (p := p) (by rw [h0]; norm_num), hc, hre]
        norm_num
    · have hc : firstCoord p = p.1 := firstCoord_of_ge (by rw [h]; norm_num)
      refine .inl ⟨firstDepth_eq_zero_iff.2 ⟨?_, ?_, .inr (.inl h)⟩, ?_, fun h0 => ?_⟩
      · rw [h]
        norm_num
      · rwa [hc]
      · rwa [hc]
      · rw [h0] at h
        norm_num at h
    · have hc : firstCoord p = p.1 := firstCoord_of_le (by rw [h]; norm_num)
      refine .inl ⟨firstDepth_eq_zero_iff.2 ⟨?_, ?_, .inl h⟩, ?_, fun _ => h1⟩
      · rw [h]
        norm_num
      · rwa [hc]
      · rwa [hc]
    · refine .inr ⟨secondDepth_eq_zero_iff.2 ⟨?_, hr, .inr (.inl h)⟩, hre, fun h0 => ?_⟩
      · rw [h]
        norm_num
      · rw [h0] at h
        norm_num at h
    · refine .inr ⟨secondDepth_eq_zero_iff.2 ⟨?_, hr, .inl h⟩, hre, fun _ => h1⟩
      rw [h]
      norm_num
    · refine .inr ⟨secondDepth_eq_zero_iff.2 ⟨hz, him.le, .inr (.inr him)⟩, hre, fun _ => ?_⟩
      rw [him]
      norm_num

/-- The point of the model at an integer point. -/
private def corner (P : Point) : ℂ × ℝ := (⟨(176 - P.2.1) / 48, (P.1 - 144) / 48⟩, (P.2.2 + 16) / 8)

/-- The edge of the model at an edge with integer corners. -/
private def side (e : Point × Point) : Set (ℂ × ℝ) := segment ℝ (corner e.1) (corner e.2)

/-- The place of an edge. -/
private theorem image_place_segment (e : Point × Point) :
    place '' segment ℝ (point (1 / 8) e.1) (point (1 / 8) e.2) = side e := by
  have h (P : Point) : place (point (1 / 8) P) = corner P := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [place, corner] <;> ring
  have h1 (x y : EuclideanSpace ℝ (Fin 3)) (u v : ℝ) (huv : u + v = 1) :
      place (u • x + v • y) = u • place x + v • place y := by
    obtain rfl : v = 1 - u := by linarith
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [place] <;> ring
  rw [side, ← h, ← h]
  ext q
  constructor
  · rintro ⟨_, ⟨u, v, hu, hv, huv, rfl⟩, rfl⟩
    exact ⟨u, v, hu, hv, huv, (h1 _ _ _ _ huv).symm⟩
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    exact ⟨_, ⟨u, v, hu, hv, huv, rfl⟩, h1 _ _ _ _ huv⟩

/-- The pieces of the polygon with the signs `a` and `b`: a leg, and the straight edges at it. -/
private def pieces (a b : ℤ) : List (Point × Point) := [
  ((144 + 48 * b, 176 - 96 * a, -16), (144 + 48 * b, 176 - 96 * a, -10)),
  ((144 + 48 * b, 176 - 96 * a, -10), (144 - 96 * a, 176 - 48 * b, -9)),
  ((144 - 96 * a, 176 - 48 * b, -9), (144 - 48 * b, 176 + 96 * a, -8)),
  ((144 - 48 * b, 176 + 96 * a, -8), (144 + 96 * a, 176 + 48 * b, -7)),
  ((144 + 96 * a, 176 + 48 * b, -7), (144 + 48 * b, 176 - 96 * a, -6)),
  ((144 + 48 * b, 176 - 96 * a, -6), (144 + 48 * b, 176 - 96 * a, 8)),
  ((144 + 48 * b, 272, 8), (144 + 48 * b, 232, 8)),
  ((144 + 48 * b, 232, 8), (144 + 48 * b, 216, 8)),
  ((144 + 48 * b, 216, 8), (144 + 48 * b, 136, 8)),
  ((144 + 48 * b, 136, 8), (144 + 48 * b, 120, 8)),
  ((144 + 48 * b, 120, 8), (144 + 48 * b, 80, 8)),
  ((144 + 48 * b, 176 - 48 * a, -16), (144 + 48 * b, 176 - 96 * a, -16)),
  ((-48, 176 - 48 * a, 0), (88, 176 - 48 * a, 0)),
  ((88, 176 - 48 * a, 0), (104, 176 - 48 * a, 0)),
  ((104, 176 - 48 * a, 0), (184, 176 - 48 * a, 0)),
  ((184, 176 - 48 * a, 0), (200, 176 - 48 * a, 0)),
  ((200, 176 - 48 * a, 0), (336, 176 - 48 * a, 0)),
  ((144 + 48 * b, 176 - 48 * a, -16), (144 + 192 * b, 176 - 48 * a, -16)),
  ((144 + 192 * b, 176 - 48 * a, -16), (144 + 192 * b, 176 - 48 * a, 0))]

/-- The polygon consists of its pieces. -/
private theorem image_place_carrier : place '' (polyLink 1 (1 / 8) [modelVertices]).carrier =
    {q | ∃ a ∈ [(1 : ℤ), -1], ∃ b ∈ [(1 : ℤ), -1], ∃ e ∈ pieces a b, q ∈ side e} := by
  have h1 : ∀ e ∈ edgesOf modelVertices, ∃ a ∈ [(1 : ℤ), -1], ∃ b ∈ [(1 : ℤ), -1],
      e ∈ pieces a b ∨ e.swap ∈ pieces a b := by
    decide +kernel
  have h2 : ∀ a ∈ [(1 : ℤ), -1], ∀ b ∈ [(1 : ℤ), -1], ∀ e ∈ pieces a b,
      e ∈ edgesOf modelVertices ∨ e.swap ∈ edgesOf modelVertices := by
    decide +kernel
  have h3 (e : Point × Point) : side e.swap = side e := segment_symm ..
  have h4 (e : Point × Point) (he : e ∈ edgesOf modelVertices) :
      side e ⊆ place '' (polyLink 1 (1 / 8) [modelVertices]).carrier := by
    rw [← image_place_segment]
    refine image_mono fun x hx => ⟨(point (1 / 8) e.1, point (1 / 8) e.2), ⟨0, ?_⟩, hx⟩
    rw [polyLink, edgeList_map]
    exact List.mem_map.2 ⟨e, he, rfl⟩
  ext q
  constructor
  · rintro ⟨x, ⟨e, ⟨i, he⟩, hx⟩, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [polyLink, edgeList_map] at he
    obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
    have hq : place x ∈ side e := image_place_segment e ▸ mem_image_of_mem _ hx
    obtain ⟨a, ha, b, hb, h | h⟩ := h1 e he'
    exacts [⟨a, ha, b, hb, e, h, hq⟩, ⟨a, ha, b, hb, e.swap, h, (h3 e).symm ▸ hq⟩]
  · rintro ⟨a, ha, b, hb, e, he, hq⟩
    rcases h2 a ha b hb e he with h | h
    exacts [h4 e h hq, h4 _ h ((h3 e).symm ▸ hq)]

/-- A path is a segment where it is affine. -/
private theorem image_Icc {f : ℝ → ℂ × ℝ} {s t : ℝ} (hst : s ≤ t) (v w : ℂ × ℝ)
    (h : ∀ x ∈ Icc s t, f x = v + x • w) : f '' Icc s t = segment ℝ (f s) (f t) := by
  let g : ℝ →ᵃ[ℝ] ℂ × ℝ :=
    (LinearMap.toSpanSingleton ℝ (ℂ × ℝ) w).toAffineMap + AffineMap.const ℝ ℝ v
  have e : EqOn f g (Icc s t) := fun x hx => by
    rw [h x hx]
    simp [g, add_comm]
  rw [e.image_eq, ← segment_eq_Icc hst, image_segment, e (left_mem_Icc.2 hst),
    e (right_mem_Icc.2 hst)]

/-- A leg is straight where its turn is. -/
private theorem leg_Icc {s t : ℝ} (hst : s ≤ t) (c v w : ℂ)
    (h : ∀ x ∈ Icc s t, legTurn x = v + x * w) : (fun z : ℝ => (legTurn z * c, z)) '' Icc s t =
      segment ℝ (legTurn s * c, s) (legTurn t * c, t) :=
  image_Icc (f := fun z : ℝ => (legTurn z * c, z)) hst (v * c, 0) (w * c, 1) fun x hx => by
    rw [h x hx]
    refine Prod.ext ?_ ?_
    · simp
      ring
    · simp

/-- The legs of the polygon. -/
private theorem image_leg (c : ℂ) : (fun z : ℝ => (legTurn z * c, z)) '' Icc 0 3 =
    segment ℝ (c, 0) (c, 3 / 4) ∪ segment ℝ (c, 3 / 4) (-Complex.I * c, 7 / 8) ∪
      segment ℝ (-Complex.I * c, 7 / 8) (-c, 1) ∪ segment ℝ (-c, 1) (Complex.I * c, 9 / 8) ∪
        segment ℝ (Complex.I * c, 9 / 8) (c, 5 / 4) ∪ segment ℝ (c, 5 / 4) (c, 3) := by
  have ht {z : ℝ} (h1 : 3 / 4 ≤ z) (h2 : z ≤ 5 / 4) : legTime z = 8 * z - 6 := by
    rw [legTime, min_eq_right (by linarith), max_eq_right (by linarith)]
  have e1 := leg_Icc (s := 0) (t := 3 / 4) (by norm_num) c 1 0 fun x hx => by
    rw [legTurn_eq_one (.inl hx.2), mul_zero, add_zero]
  have e2 := leg_Icc (s := 3 / 4) (t := 7 / 8) (by norm_num) c ⟨7, 6⟩ ⟨-8, -8⟩ fun x hx => by
    rw [legTurn, ht hx.1 (hx.2.trans (by norm_num)), abs_of_nonpos (by linarith [hx.2]),
      abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith [hx.2])]
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  have e3 := leg_Icc (s := 7 / 8) (t := 1) (by norm_num) c ⟨7, -8⟩ ⟨-8, 8⟩ fun x hx => by
    rw [legTurn, ht (le_trans (by norm_num) hx.1) (hx.2.trans (by norm_num)),
      abs_of_nonpos (by linarith [hx.2]), abs_of_nonneg (by linarith [hx.1]),
      abs_of_nonpos (by linarith [hx.2])]
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  have e4 := leg_Icc (s := 1) (t := 9 / 8) (by norm_num) c ⟨-9, -8⟩ ⟨8, 8⟩ fun x hx => by
    rw [legTurn, ht (le_trans (by norm_num) hx.1) (hx.2.trans (by norm_num)),
      abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith [hx.1]),
      abs_of_nonpos (by linarith [hx.2])]
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  have e5 := leg_Icc (s := 9 / 8) (t := 5 / 4) (by norm_num) c ⟨-9, 10⟩ ⟨8, -8⟩ fun x hx => by
    rw [legTurn, ht (le_trans (by norm_num) hx.1) hx.2,
      abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith [hx.1]),
      abs_of_nonneg (by linarith [hx.1])]
    refine Complex.ext ?_ ?_ <;> simp <;> ring
  have e6 := leg_Icc (s := 5 / 4) (t := 3) (by norm_num) c 1 0 fun x hx => by
    rw [legTurn_eq_one (.inr hx.1), mul_zero, add_zero]
  have v0 : legTurn 0 = 1 := legTurn_eq_one (.inl (by norm_num))
  have v1 : legTurn (3 / 4) = 1 := legTurn_eq_one (.inl le_rfl)
  have v2 : legTurn (7 / 8) = -Complex.I := by
    rw [legTurn, ht (by norm_num) (by norm_num)]
    refine Complex.ext ?_ ?_ <;> norm_num [abs_of_pos, abs_of_neg]
  have v3 : legTurn 1 = -1 := by
    rw [legTurn, ht (by norm_num) (by norm_num)]
    refine Complex.ext ?_ ?_ <;> norm_num [abs_of_pos, abs_of_neg]
  have v4 : legTurn (9 / 8) = Complex.I := by
    rw [legTurn, ht (by norm_num) (by norm_num)]
    refine Complex.ext ?_ ?_ <;> norm_num [abs_of_pos, abs_of_neg]
  have v5 : legTurn (5 / 4) = 1 := legTurn_eq_one (.inr le_rfl)
  have v6 : legTurn 3 = 1 := legTurn_eq_one (.inr (by norm_num))
  rw [v0, v1, one_mul] at e1
  rw [v1, v2, one_mul] at e2
  rw [v2, v3, neg_one_mul] at e3
  rw [v3, v4, neg_one_mul] at e4
  rw [v4, v5, one_mul] at e5
  rw [v5, v6, one_mul] at e6
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6]
  simp only [← image_union]
  rw [Icc_union_Icc_eq_Icc, Icc_union_Icc_eq_Icc, Icc_union_Icc_eq_Icc, Icc_union_Icc_eq_Icc,
    Icc_union_Icc_eq_Icc] <;> norm_num

/-- The leg among the pieces. -/
private theorem leg_eq (a b : ℤ) : {q | ∃ e ∈ (pieces a b).take 6, q ∈ side e} =
    (fun z : ℝ => (legTurn z * ⟨2 * a, b⟩, z)) '' Icc 0 3 := by
  rw [image_leg]
  have h1 : corner (144 + 48 * b, 176 - 96 * a, -16) = (⟨2 * a, b⟩, 0) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [corner]
    ring
  have h2 : corner (144 + 48 * b, 176 - 96 * a, -10) = (⟨2 * a, b⟩, 3 / 4) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [corner] <;> ring
  have h3 : corner (144 - 96 * a, 176 - 48 * b, -9) = (-Complex.I * ⟨2 * a, b⟩, 7 / 8) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [corner] <;> ring
  have h4 : corner (144 - 48 * b, 176 + 96 * a, -8) = (-⟨2 * a, b⟩, 1) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [corner] <;> ring
  have h5 : corner (144 + 96 * a, 176 + 48 * b, -7) = (Complex.I * ⟨2 * a, b⟩, 9 / 8) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [corner] <;> ring
  have h6 : corner (144 + 48 * b, 176 - 96 * a, -6) = (⟨2 * a, b⟩, 5 / 4) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [corner] <;> ring
  have h7 : corner (144 + 48 * b, 176 - 96 * a, 8) = (⟨2 * a, b⟩, 3) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [corner] <;> ring
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
  ext q
  simp [pieces, side, or_assoc]

/-- The straight edges among the pieces. -/
private theorem straight_eq (a b : ℤ) : {q | ∃ e ∈ (pieces a b).drop 6, q ∈ side e} =
    (fun x : ℝ => ((⟨x, b⟩, 3) : ℂ × ℝ)) '' Icc (-2) 2 ∪
      (fun x : ℝ => ((⟨x * a, b⟩, 0) : ℂ × ℝ)) '' Icc 1 2 ∪
      (fun x : ℝ => ((⟨a, x⟩, 2) : ℂ × ℝ)) '' Icc (-4) 4 ∪
      (fun x : ℝ => ((⟨a, x * b⟩, 0) : ℂ × ℝ)) '' Icc 1 4 ∪
      (fun x : ℝ => ((⟨a, 4 * b⟩, x) : ℂ × ℝ)) '' Icc 0 2 := by
  have e1 {s t : ℝ} (hst : s ≤ t) := image_Icc (f := fun x => (⟨x, b⟩, 3)) hst (⟨0, b⟩, 3) (1, 0)
    fun x _ => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  have e2 := image_Icc (f := fun x => (⟨x * a, b⟩, 0)) one_le_two (⟨0, b⟩, 0) (⟨a, 0⟩, 0)
    fun x _ => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  have e3 {s t : ℝ} (hst : s ≤ t) := image_Icc (f := fun x => (⟨a, x⟩, 2)) hst (⟨a, 0⟩, 2)
    (Complex.I, 0) fun x _ => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  have e4 := image_Icc (f := fun x => (⟨a, x * b⟩, 0)) (s := 1) (t := 4) (by norm_num) (⟨a, 0⟩, 0)
    (⟨0, b⟩, 0) fun x _ => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  have e5 := image_Icc (f := fun x => (⟨a, 4 * b⟩, x)) zero_le_two (⟨a, 4 * b⟩, 0) (0, 1)
    fun x _ => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  have h1 (y : ℤ) : corner (144 + 48 * b, y, 8) = (⟨(176 - y) / 48, b⟩, 3) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [corner]
    norm_num
  have h2 (x : ℤ) : corner (x, 176 - 48 * a, 0) = (⟨a, (x - 144) / 48⟩, 2) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [corner]
    norm_num
  have h3 : corner (144 + 48 * b, 176 - 48 * a, -16) = (⟨a, b⟩, 0) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [corner]
  have h4 : corner (144 + 48 * b, 176 - 96 * a, -16) = (⟨2 * a, b⟩, 0) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [corner]
    ring
  have h5 : corner (144 + 192 * b, 176 - 48 * a, -16) = (⟨a, 4 * b⟩, 0) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [corner]
    ring
  have h6 : 192 * (b : ℝ) / 48 = 4 * b := by
    ring
  have i1 : Icc (-2 : ℝ) 2 = Icc (-2) (-(7 / 6)) ∪ Icc (-(7 / 6)) (-(5 / 6)) ∪
      Icc (-(5 / 6)) (5 / 6) ∪ Icc (5 / 6) (7 / 6) ∪ Icc (7 / 6) 2 := by
    rw [Icc_union_Icc_eq_Icc, Icc_union_Icc_eq_Icc, Icc_union_Icc_eq_Icc,
      Icc_union_Icc_eq_Icc] <;> norm_num
  have i2 : Icc (-4 : ℝ) 4 = Icc (-4) (-(7 / 6)) ∪ Icc (-(7 / 6)) (-(5 / 6)) ∪
      Icc (-(5 / 6)) (5 / 6) ∪ Icc (5 / 6) (7 / 6) ∪ Icc (7 / 6) 4 := by
    rw [Icc_union_Icc_eq_Icc, Icc_union_Icc_eq_Icc, Icc_union_Icc_eq_Icc,
      Icc_union_Icc_eq_Icc] <;> norm_num
  rw [e2, e4, e5, i1, i2]
  simp only [image_union]
  rw [e1 (by norm_num), e1 (by norm_num), e1 (by norm_num), e1 (by norm_num), e1 (by norm_num),
    e3 (by norm_num), e3 (by norm_num), e3 (by norm_num), e3 (by norm_num), e3 (by norm_num)]
  ext q
  simp [pieces, side, or_assoc, h1, h2, h3, h4, h5, h6]
  norm_num

/-- **The pieces of the polygon.** -/
private theorem carrier_eq : place '' (polyLink 1 (1 / 8) [modelVertices]).carrier =
    legs legTurn ∪ straightEdges := by
  have hs (x : ℝ) {r : ℝ} (hr : 0 ≤ r) : |x| = r ↔ ∃ a ∈ [(1 : ℤ), -1], x = r * a := by
    rw [abs_eq hr]
    simp
  have h1 (a b : ℤ) (q : ℂ × ℝ) : (∃ e ∈ pieces a b, q ∈ side e) ↔
      q ∈ (fun z : ℝ => (legTurn z * ⟨2 * a, b⟩, z)) '' Icc 0 3 ∪
        ((fun x : ℝ => ((⟨x, b⟩, 3) : ℂ × ℝ)) '' Icc (-2) 2 ∪
          (fun x : ℝ => ((⟨x * a, b⟩, 0) : ℂ × ℝ)) '' Icc 1 2 ∪
          (fun x : ℝ => ((⟨a, x⟩, 2) : ℂ × ℝ)) '' Icc (-4) 4 ∪
          (fun x : ℝ => ((⟨a, x * b⟩, 0) : ℂ × ℝ)) '' Icc 1 4 ∪
          (fun x : ℝ => ((⟨a, 4 * b⟩, x) : ℂ × ℝ)) '' Icc 0 2) := by
    rw [← leg_eq, ← straight_eq, ← List.take_append_drop 6 (pieces a b)]
    simp only [List.mem_append, or_and_right, exists_or]
    rfl
  rw [image_place_carrier]
  ext q
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    rw [h1 a b] at h
    have ha' : |(a : ℝ)| = 1 := (hs _ zero_le_one).2 ⟨a, ha, (one_mul _).symm⟩
    have hb' : |(b : ℝ)| = 1 := (hs _ zero_le_one).2 ⟨b, hb, (one_mul _).symm⟩
    rcases h with ⟨z, hz, rfl⟩ | (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) |
      ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · refine .inl ⟨hz, _, ?_, ?_, rfl⟩
      · rw [abs_mul, ha']
        norm_num
      · exact hb'
    · exact .inr (.inl ⟨rfl, hb', abs_le.2 hx⟩)
    · refine .inr (.inr (.inl ⟨rfl, hb', ?_⟩))
      rw [abs_mul, ha', mul_one, abs_of_nonneg (zero_le_one.trans hx.1)]
      exact hx
    · exact .inr (.inr (.inr (.inl ⟨rfl, ha', abs_le.2 hx⟩)))
    · refine .inr (.inr (.inr (.inr (.inl ⟨rfl, ha', ?_⟩))))
      rw [abs_mul, hb', mul_one, abs_of_nonneg (zero_le_one.trans hx.1)]
      exact hx
    · refine .inr (.inr (.inr (.inr (.inr ⟨hx, ha', ?_⟩))))
      rw [abs_mul, hb']
      norm_num
  · obtain ⟨⟨x, y⟩, z⟩ := q
    rintro (⟨hz, ⟨r, s⟩, hre, him, h⟩ | ⟨h, him, hr⟩ | ⟨h, him, hr⟩ | ⟨h, hre, hr⟩ |
      ⟨h, hre, hr⟩ | ⟨hz, hre, him⟩)
    · obtain ⟨a, ha, rfl⟩ := (hs _ zero_le_two).1 hre
      obtain ⟨b, hb, rfl⟩ := (hs _ zero_le_one).1 him
      refine ⟨a, ha, b, hb, (h1 a b _).2 (.inl ⟨z, hz, Prod.ext ?_ rfl⟩)⟩
      rw [h, one_mul]
    · obtain ⟨b, hb, rfl⟩ := (hs _ zero_le_one).1 him
      obtain rfl : z = 3 := h
      exact ⟨1, by simp, b, hb, (h1 1 b _).2 (.inr (.inl (.inl (.inl (.inl ⟨x, abs_le.1 hr,
        by rw [one_mul]⟩)))))⟩
    · obtain ⟨b, hb, rfl⟩ := (hs _ zero_le_one).1 him
      obtain ⟨a, ha, hx⟩ := (hs x (abs_nonneg x)).1 rfl
      obtain rfl : z = 0 := h
      exact ⟨a, ha, b, hb, (h1 a b _).2 (.inr (.inl (.inl (.inl (.inr ⟨|x|, hr,
        by simp only [one_mul, ← hx]⟩)))))⟩
    · obtain ⟨a, ha, rfl⟩ := (hs _ zero_le_one).1 hre
      obtain rfl : z = 2 := h
      exact ⟨a, ha, 1, by simp, (h1 a 1 _).2 (.inr (.inl (.inl (.inr ⟨y, abs_le.1 hr,
        by rw [one_mul]⟩))))⟩
    · obtain ⟨a, ha, rfl⟩ := (hs _ zero_le_one).1 hre
      obtain ⟨b, hb, hy⟩ := (hs y (abs_nonneg y)).1 rfl
      obtain rfl : z = 0 := h
      exact ⟨a, ha, b, hb, (h1 a b _).2 (.inr (.inl (.inr ⟨|y|, hr,
        by simp only [one_mul, ← hy]⟩)))⟩
    · obtain ⟨a, ha, rfl⟩ := (hs _ zero_le_one).1 hre
      obtain ⟨b, hb, rfl⟩ := (hs _ zero_le_four).1 him
      exact ⟨a, ha, b, hb, (h1 a b _).2 (.inr (.inr ⟨z, hz, by rw [one_mul]⟩))⟩

/-- **The polygon of the model is its knot**, up to a homeomorphism of space which is the place of
the model above the second rectangle. -/
theorem exists_homeomorph_modelPolygon : ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ ℂ × ℝ,
    h '' (polyLink 1 (1 / 8) [modelVertices]).carrier = knot ∧
      ∀ x, x 0 ∈ Icc 12 24 → x 1 ∈ Icc 16 28 → x 2 ∈ Icc 0 1 → h x = place x := by
  obtain ⟨H, hH, hid⟩ := exists_homeomorph_legTurn
  refine ⟨place.trans H, ?_, fun x _ _ hx => hid _ (.inr (.inl ?_))⟩
  · rw [show ⇑(place.trans H) = H ∘ place from rfl, image_comp, carrier_eq, knot_eq, image_union]
    congr 1
    · have h1 (z : ℝ) {c : ℂ} (hre : |c.re| = 2) (him : |c.im| = 1) :
          H (legTurn z * c, z) = (turn z * c, z) := by
        refine hH c z ((Complex.norm_le_abs_re_add_abs_im c).trans ?_)
        rw [hre, him]
        norm_num
      ext ⟨w, z⟩
      constructor
      · rintro ⟨⟨w', z'⟩, ⟨hz, c, hre, him, h⟩, h'⟩
        obtain rfl : w' = legTurn z' * c := h
        rw [h1 z' hre him] at h'
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
        exact ⟨hz, c, hre, him, rfl⟩
      · rintro ⟨hz, c, hre, him, h⟩
        obtain rfl : w = turn z * c := h
        exact ⟨(legTurn z * c, z), ⟨hz, c, hre, him, rfl⟩, h1 z hre him⟩
    · refine (EqOn.image_eq fun q hq => hid q ?_).trans (image_id _)
      rcases hq with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
      · exact .inr (.inl (by rw [h]; norm_num))
      · exact .inl (by rw [h]; norm_num)
      · exact .inr (.inl (by rw [h]; norm_num))
      · exact .inl (by rw [h]; norm_num)
      · exact .inr (.inr (h ▸ Complex.abs_im_le_norm q.1))
  · show 3 / 2 ≤ x 2 + 2
    linarith [hx.1]

end FurtherProofs.HaydenSundberg.Plumbing
