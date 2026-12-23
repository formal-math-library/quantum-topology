/-
The web given by heights on all bricks, tilted so that its rows are horizontal.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.BrickSegments
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Stacks

/-!
# Brick webs as stacks of rows

The rows of the bricks of `GlFoam.Brick` rise to the right. A shear makes them horizontal; then the
web given by heights on all bricks is a stack of the pictures of two rows of heights.

* `FoamCat.Sl2.tilt`: the shear.
* `FoamCat.Sl2.tilt_image_support`, `FoamCat.Sl2.tilt_image_brickVertices`: the stack of rows and
  its vertices.
* `FoamCat.Sl2.exists_index_line`: the thickness and the direction of an edge that crosses a row.
-/

open Set GlFoam.Brick

noncomputable section

namespace FoamCat.Sl2

/-- The shear that makes the rows of bricks horizontal. -/
def tilt : (ℝ × ℝ) ≃ₜ ℂ where
  toFun p := ⟨p.1, p.2 - p.1 + 1 / 2⟩
  invFun z := (z.re, z.im + z.re - 1 / 2)
  left_inv p := Prod.ext rfl (by simp only; ring)
  right_inv z := Complex.ext rfl (by simp only; ring)
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 - p.1 + 1 / 2))
  continuous_invFun := by fun_prop

/-- The tilted point. -/
theorem tilt_apply (p : ℝ × ℝ) : tilt p = ⟨p.1, p.2 - p.1 + 1 / 2⟩ := rfl

variable {W : ℤ × ℤ → ℤ}

/-- The points of a brick web. -/
theorem mem_support_brickSegments {p : ℝ × ℝ} : p ∈ (brickSegments W).support ↔
    ∃ i j : ℤ, W (i, j) ≠ W (i, j - 1) ∧ p.2 = i + 2 * j - 1 ∧ (i : ℝ) ≤ p.1 ∧ p.1 ≤ i + 1 ∨
      W (i - 1, j) ≠ W (i, j) ∧ p.1 = i ∧ (i : ℝ) + 2 * j - 1 ≤ p.2 ∧ p.2 ≤ i + 2 * j ∨
      W (i - 1, j + 1) ≠ W (i, j) ∧ p.1 = i ∧ (i : ℝ) + 2 * j ≤ p.2 ∧ p.2 ≤ i + 2 * j + 1 := by
  have h : p ∈ (brickSegments W).support ↔ ∃ s : Segment, W (leftBrick s) ≠ W (rightBrick s) ∧
      p ∈ segment ℝ (point (start s)) (point (finish s)) := by
    simp only [ThickSegments.support, mem_iUnion, carrier_brickSegments]
    exact Subtype.exists.trans
      (exists_congr fun s => ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩)
  rw [h, Prod.exists, Prod.exists]
  refine exists_congr fun i => exists_congr fun j => ?_
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ]
  simp only [leftBrick, rightBrick, start, finish, point, IsEmpty.exists_iff, or_false]
  push_cast
  rw [mem_segment_left (by linarith), mem_segment_right (by linarith),
    mem_segment_right (by linarith)]

/-- **A brick web is a stack of rows.** -/
theorem tilt_image_support (W : ℤ × ℤ → ℤ) :
    tilt '' (brickSegments W).support = rowsPicture fun N i => W (i, N) := by
  ext z
  obtain ⟨⟨x, y⟩, rfl⟩ := tilt.surjective z
  rw [tilt.injective.mem_set_image, mem_support_brickSegments]
  simp only [rowsPicture, tilt_apply, mem_ofPred_eq, rowPicture, bar, mem_Icc]
  constructor
  · rintro ⟨i, j, ⟨h, h₁, h₂, h₃⟩ | ⟨h, h₁, h₂, h₃⟩ | ⟨h, h₁, h₂, h₃⟩⟩
    · exact ⟨j, by constructor <;> linarith, i,
        .inr ⟨⟨by constructor <;> linarith, by linarith⟩, h.symm⟩⟩
    · rcases le_total (2 * j - 1 / 2 : ℝ) (y - x) with h₄ | h₄
      · refine ⟨j + 1, ?_, i, .inl ⟨h₁, .inl ⟨?_, ?_⟩⟩⟩
        · push_cast
          constructor <;> linarith
        · push_cast
          linarith
        · rwa [add_sub_cancel_right]
      · exact ⟨j, by constructor <;> linarith, i, .inl ⟨h₁, .inr (.inr ⟨by linarith, h⟩)⟩⟩
    · refine ⟨j + 1, ?_, i, .inl ⟨h₁, .inr (.inl ⟨?_, ?_, ?_⟩)⟩⟩
      · push_cast
        constructor <;> linarith
      · push_cast
        linarith
      · push_cast
        linarith
      · rwa [add_sub_cancel_right]
  · rintro ⟨N, ⟨h₁, h₂⟩, i, ⟨h, ⟨h₃, h₄⟩ | ⟨h₃, h₄, h₅⟩ | ⟨h₃, h₄⟩⟩ | ⟨⟨⟨h₃, h₄⟩, h⟩, h₅⟩⟩
    · refine ⟨i, N - 1, .inr (.inl ⟨h₄, h, ?_, ?_⟩)⟩ <;> push_cast <;> linarith
    · refine ⟨i, N - 1, .inr (.inr ⟨by rwa [sub_add_cancel], h, ?_, ?_⟩)⟩ <;> push_cast <;> linarith
    · exact ⟨i, N, .inr (.inl ⟨h₄, h, by linarith, by linarith⟩)⟩
    · exact ⟨i, N, .inl ⟨h₅.symm, by linarith, by linarith, by linarith⟩⟩

/-- The vertices of a brick web. -/
theorem mem_brickVertices {p : ℝ × ℝ} : p ∈ brickVertices W ↔ ∃ i j : ℤ,
    p = point (i, i + 2 * j - 1) ∧ W (i - 1, j) ≠ W (i, j) ∧ W (i - 1, j) ≠ W (i, j - 1) ∧
        W (i, j - 1) ≠ W (i, j) ∨
      p = point (i, i + 2 * j) ∧ W (i - 1, j) ≠ W (i, j) ∧ W (i - 1, j + 1) ≠ W (i, j) ∧
        W (i - 1, j) ≠ W (i - 1, j + 1) := by
  have h₁ (i j : ℤ) : (∀ s ∈ segmentsAt (i, i + 2 * j - 1), W (leftBrick s) ≠ W (rightBrick s)) ↔
      W (i - 1, j) ≠ W (i, j) ∧ W (i - 1, j) ≠ W (i, j - 1) ∧ W (i, j - 1) ≠ W (i, j) := by
    rw [segmentsAt_corner]
    simp [leftBrick, rightBrick]
    tauto
  have h₂ (i j : ℤ) : (∀ s ∈ segmentsAt (i, i + 2 * j), W (leftBrick s) ≠ W (rightBrick s)) ↔
      W (i - 1, j) ≠ W (i, j) ∧ W (i - 1, j + 1) ≠ W (i, j) ∧ W (i - 1, j) ≠ W (i - 1, j + 1) := by
    rw [segmentsAt_middle]
    simp [leftBrick, rightBrick]
    tauto
  constructor
  · rintro ⟨⟨i, y⟩, h, rfl⟩
    obtain ⟨j, rfl | rfl⟩ := exists_eq_middle_or_corner i y
    exacts [⟨i, j, .inr ⟨rfl, (h₂ i j).1 h⟩⟩, ⟨i, j, .inl ⟨rfl, (h₁ i j).1 h⟩⟩]
  · rintro ⟨i, j, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    exacts [⟨_, (h₁ i j).2 h, rfl⟩, ⟨_, (h₂ i j).2 h, rfl⟩]

/-- The vertices of a brick web are those of the stack of rows. -/
theorem tilt_image_brickVertices (W : ℤ × ℤ → ℤ) :
    tilt '' brickVertices W = rowsNodes fun N i => W (i, N) := by
  ext z
  obtain ⟨⟨x, y⟩, rfl⟩ := tilt.surjective z
  rw [tilt.injective.mem_set_image, mem_brickVertices]
  simp only [rowsNodes, rowNodes, tilt_apply, mem_ofPred_eq, point, Prod.mk.injEq]
  push_cast
  constructor
  · rintro ⟨i, j, ⟨⟨rfl, rfl⟩, h⟩ | ⟨⟨rfl, rfl⟩, h⟩⟩
    · exact ⟨j, i, rfl, .inl ⟨by ring, h⟩⟩
    · refine ⟨j + 1, i, rfl, .inr ⟨?_, by rwa [add_sub_cancel_right]⟩⟩
      push_cast
      ring
  · rintro ⟨N, i, rfl, ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · exact ⟨i, N, .inl ⟨⟨rfl, by linarith⟩, h'⟩⟩
    · refine ⟨i, N - 1, .inr ⟨⟨rfl, ?_⟩, by rwa [sub_add_cancel]⟩⟩
      push_cast
      linarith

/-- **The edge of a brick web between two bricks of one row** crosses the line through that row. It
is directed down if the height is greater on its right. -/
theorem exists_index_line {i N : ℤ} (h : W (i - 1, N) ≠ W (i, N)) :
    ∃ f : (brickSegments W).Index,
      (brickSegments W).thickness f = (W (i, N) - W (i - 1, N)).natAbs ∧
      (∀ s : ℝ, tilt ((brickSegments W).point f s) =
        ⟨i, 2 * N + (if W (i - 1, N) < W (i, N) then 1 / 2 - s else s - 1 / 2)⟩) ∧
      ∀ g, tilt.symm ⟨i, 2 * N⟩ ∈ (brickSegments W).carrier g → g = f := by
  let f : (brickSegments W).Index := ⟨((i, N), 1), h⟩
  have hf (s : ℝ) : tilt ((brickSegments W).point f s) =
      ⟨i, 2 * N + (if W (i - 1, N) < W (i, N) then 1 / 2 - s else s - 1 / 2)⟩ := by
    unfold ThickSegments.point
    rw [tilt_apply, AffineMap.fst_lineMap, AffineMap.snd_lineMap, AffineMap.lineMap_apply_ring',
      AffineMap.lineMap_apply_ring']
    rcases h.lt_or_gt with h₁ | h₁
    · simp [f, brickSegments, leftBrick, rightBrick, start, finish, point, h₁, h₁.not_gt]
      ring
    · simp [f, brickSegments, leftBrick, rightBrick, start, finish, point, h₁, h₁.not_gt]
      ring
  refine ⟨f, ?_, hf, fun g hg => (isEmbedded_brickSegments W).eq_of_point_mem (s := 1 / 2)
    (by norm_num) ?_⟩
  · change (W (i - 1, N) - W (i, N)).natAbs = _
    omega
  · rwa [← tilt.symm_apply_apply ((brickSegments W).point f _), hf, sub_self, ite_self, add_zero]

end FoamCat.Sl2
