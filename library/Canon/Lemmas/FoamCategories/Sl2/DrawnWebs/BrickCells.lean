/-
The bricks of the plane as closed rectangles.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.BrickSegments
import Canon.Lemmas.FoamCategories.Sl2.Webs.RectangleClosures
import Mathlib.Analysis.Convex.Topology

/-!
# Bricks as closed rectangles

The plane is covered by the bricks of `GlFoam.Brick`. Two of them meet in a segment of the grid or
not at all.

* `FoamCat.Sl2.brickCell`: the rectangle of a brick.
* `FoamCat.Sl2.brickAt`: a brick in which a point lies.
* `FoamCat.Sl2.mem_segment_iff`: the segments of the grid are where two bricks meet.
-/

open Set Filter Topology GlFoam.Brick

namespace FoamCat.Sl2

variable {p q r : ℤ × ℤ} {z : ℝ × ℝ}

/-- The rectangle of a brick. -/
def brickCell (p : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Icc (p.1 : ℝ) (p.1 + 1) ×ˢ Icc (p.1 + 2 * p.2 - 1 : ℝ) (p.1 + 2 * p.2 + 1)

/-- The point half way between the middles of two bricks. -/
noncomputable def brickMiddle (p q : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 + q.1 + 1) / 2, (p.1 + 2 * p.2 + (q.1 + 2 * q.2)) / 2)

/-- A brick in which a point lies. -/
noncomputable def brickAt (z : ℝ × ℝ) : ℤ × ℤ := (⌊z.1⌋, ⌊(z.2 - ⌊z.1⌋ + 1) / 2⌋)

/-- The brick at a point contains it. -/
theorem mem_brickCell_brickAt (z : ℝ × ℝ) : z ∈ brickCell (brickAt z) := by
  have h₁ := Int.floor_le z.1
  have h₂ := Int.lt_floor_add_one z.1
  have h₃ := Int.floor_le ((z.2 - ⌊z.1⌋ + 1) / 2)
  have h₄ := Int.lt_floor_add_one ((z.2 - ⌊z.1⌋ + 1) / 2)
  refine ⟨⟨h₁, h₂.le⟩, ?_, ?_⟩ <;> simp only [brickAt] <;> linarith

/-- The point between two neighbours lies in no other brick. -/
theorem brickMiddle_mem_iff (h : IsNearBrick p q) :
    brickMiddle p q ∈ brickCell r ↔ r = p ∨ r = q := by
  have e : brickMiddle p q ∈ brickCell r ↔
      (2 * r.1 ≤ p.1 + q.1 + 1 ∧ p.1 + q.1 + 1 ≤ 2 * r.1 + 2) ∧
        2 * r.1 + 4 * r.2 - 2 ≤ p.1 + 2 * p.2 + (q.1 + 2 * q.2) ∧
          p.1 + 2 * p.2 + (q.1 + 2 * q.2) ≤ 2 * r.1 + 4 * r.2 + 2 := by
    simp only [brickCell, brickMiddle, mem_prod, mem_Icc, ← @Int.cast_le ℝ]
    push_cast
    constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [e, Prod.ext_iff, Prod.ext_iff]
  unfold IsNearBrick at h
  omega

/-- Bricks that meet are neighbours. -/
theorem isNearBrick_of_mem (hp : z ∈ brickCell p) (hq : z ∈ brickCell q) : IsNearBrick p q := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hp
  obtain ⟨⟨h₁', h₂'⟩, h₃', h₄'⟩ := hq
  have e₁ : (p.1 : ℝ) ≤ q.1 + 1 := h₁.trans h₂'
  have e₂ : (q.1 : ℝ) ≤ p.1 + 1 := h₁'.trans h₂
  have e₃ : (p.1 + 2 * p.2 : ℝ) ≤ q.1 + 2 * q.2 + 2 := by linarith
  have e₄ : (q.1 + 2 * q.2 : ℝ) ≤ p.1 + 2 * p.2 + 2 := by linarith
  norm_cast at e₁ e₂ e₃ e₄
  unfold IsNearBrick
  omega

/-- A brick is the only one that contains a point in its interior. -/
theorem eq_of_mem_interior (hz : z ∈ interior (brickCell p)) (h : z ∈ brickCell q) : p = q := by
  rw [brickCell, interior_prod_eq, interior_Icc, interior_Icc] at hz
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
  obtain ⟨⟨h₁', h₂'⟩, h₃', h₄'⟩ := h
  have e₁ : p.1 < q.1 + 1 := by exact_mod_cast h₁.trans_le h₂'
  have e₂ : q.1 < p.1 + 1 := by exact_mod_cast h₁'.trans_lt h₂
  have e : p.1 = q.1 := by omega
  rw [e] at h₃ h₄
  have e₃ : (p.2 : ℝ) < q.2 + 1 := by linarith
  have e₄ : (q.2 : ℝ) < p.2 + 1 := by linarith
  norm_cast at e₃ e₄
  exact Prod.ext e (by omega)

/-- The middle of a brick is inside it. -/
theorem brickMiddle_mem_interior (p : ℤ × ℤ) : brickMiddle p p ∈ interior (brickCell p) := by
  rw [brickCell, interior_prod_eq, interior_Icc, interior_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [brickMiddle] <;> linarith

/-- Bricks are convex. -/
theorem convex_brickCell (p : ℤ × ℤ) : Convex ℝ (brickCell p) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

/-- Near a point only the bricks are met that contain it. -/
theorem eventually_mem_brickCell (z : ℝ × ℝ) : ∀ᶠ w in 𝓝 z, z ∈ brickCell (brickAt w) := by
  have h : LocallyFinite brickCell := fun z => by
    refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos,
      ((finite_Icc ⌊z.1 - 2⌋ ⌈z.1 + 1⌉).prod
        (finite_Icc ⌊(z.2 - z.1 - 4) / 2⌋ ⌈(z.2 - z.1 + 4) / 2⌉)).subset fun p ⟨w, hw, hwz⟩ => ?_⟩
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hw
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt,
      abs_lt] at hwz
    exact ⟨⟨Int.floor_le_iff.2 (by linarith), Int.le_ceil_iff.2 (by linarith)⟩,
      Int.floor_le_iff.2 (by linarith), Int.le_ceil_iff.2 (by linarith)⟩
  exact (h.eventually_subset (fun p => isClosed_Icc.prod isClosed_Icc) z).mono fun w hw =>
    hw (mem_brickCell_brickAt w)

/-- A segment of the grid is where the bricks on its two sides meet. -/
theorem mem_segment_iff {s : Segment} : z ∈ segment ℝ (point (start s)) (point (finish s)) ↔
    z ∈ brickCell (leftBrick s) ∧ z ∈ brickCell (rightBrick s) := by
  obtain ⟨⟨i, j⟩, k⟩ := s
  obtain ⟨x, y⟩ := z
  have hh (a b c : ℝ) (hbc : b ≤ c) : segment ℝ (b, a) (c, a) = Icc b c ×ˢ {a} := by
    rw [← Prod.image_mk_segment_left, segment_eq_Icc hbc, prod_singleton]
  have hv (a b c : ℝ) (hbc : b ≤ c) : segment ℝ (a, b) (a, c) = {a} ×ˢ Icc b c := by
    rw [← Prod.image_mk_segment_right, segment_eq_Icc hbc, singleton_prod]
  fin_cases k
  · simp only [start, finish, point, leftBrick, rightBrick, brickCell, Fin.zero_eta]
    push_cast
    rw [hh _ _ _ (by linarith)]
    simp only [mem_prod, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, rfl⟩
      refine ⟨⟨⟨h₁, h₂⟩, ?_, ?_⟩, ⟨h₁, h₂⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, ⟨h₁', h₂'⟩, h₃', h₄'⟩
      exact ⟨⟨h₁, h₂⟩, by linarith⟩
  all_goals
    simp only [start, finish, point, leftBrick, rightBrick, brickCell, Fin.mk_one, Fin.reduceFinMk]
    push_cast
    rw [hv _ _ _ (by linarith)]
    simp only [mem_prod, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨rfl, h₁, h₂⟩
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, ⟨h₁', h₂'⟩, h₃', h₄'⟩
      exact ⟨by linarith, by linarith, by linarith⟩

end FoamCat.Sl2
