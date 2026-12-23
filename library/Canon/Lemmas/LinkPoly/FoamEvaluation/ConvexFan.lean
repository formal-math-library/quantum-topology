/-
Fans about a point inside a weakly convex polygon.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepData
import Canon.Lemmas.LinkPoly.FoamEvaluation.QuadFan

/-!
# Fans in convex polygons

The triangles about the centre of a convex fan, straight angles allowed, meet one another only in
common corners and sides, and meet the sides of the polygon only in common corners and sides.

All points lie weakly on the inner side of the line of each side. The sides on one such line run
the same way and follow each other, so none has a point of the polygon strictly inside it.

* `GlFoam.IsConvexFan.no_skip`: no point of the polygon is strictly inside a side.
* `GlFoam.IsConvexFan.fan_inter`, `GlFoam.IsConvexFan.fan_side`,
  `GlFoam.IsConvexFan.fan_corner`, `GlFoam.IsConvexFan.fan_affineIndependent`: the fan is
  embedded.
-/

namespace GlFoam

/-- The corners of a triangle. -/
theorem range_triangle {α : Type*} (a b c : α) : Set.range ![a, b, c] = {a, b, c} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp [eq_comm]

/-- The position along the line through `a` and `b`. -/
private def along (a b y : ℝ × ℝ) : ℝ := (b.1 - a.1) * (y.1 - a.1) + (b.2 - a.2) * (y.2 - a.2)

/-- The affine function of a line at a point in the coordinates of a triangle. -/
private theorem sideForm_combination (σ : ℝ) (p q c a b : ℝ × ℝ) (u v : ℝ) :
    sideForm σ p q (c + u • (a - c) + v • (b - c)) =
      (1 - u - v) * sideForm σ p q c + u * sideForm σ p q a + v * sideForm σ p q b := by
  simp only [sideForm_apply, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The affine function of a line vanishes at its two points. -/
private theorem sideForm_left (σ : ℝ) (a b : ℝ × ℝ) : sideForm σ a b a = 0 := by
  simp [sideForm_apply, det2]

/-- The affine function of a line vanishes at its two points. -/
private theorem sideForm_right (σ : ℝ) (a b : ℝ × ℝ) : sideForm σ a b b = 0 := by
  rw [sideForm_apply, det2]
  ring

namespace IsConvexFan

variable {n : ℕ} [NeZero n] {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ} {σ : ℝ} (h : IsConvexFan P C σ)
include h

/-- The centre is strictly on the inner side of every side. -/
theorem sideForm_centre_pos (i : Fin n) : 0 < sideForm σ (P i) (P (i + 1)) C := by
  have := h.turn i
  simp only [sideForm_apply, det2, Prod.fst_sub, Prod.snd_sub] at this ⊢
  linarith

/-- Every point is weakly on the inner side of every side. -/
theorem sideForm_nonneg (i k : Fin n) : 0 ≤ sideForm σ (P i) (P (i + 1)) (P k) := by
  rw [sideForm_apply]
  exact h.side i k

/-- A point between two others on the line of a side starts a side on that line. -/
private theorem succ_of_between (i : Fin n) {a b k : Fin n}
    (ha : sideForm σ (P i) (P (i + 1)) (P a) = 0) (hb : sideForm σ (P i) (P (i + 1)) (P b) = 0)
    (hk : sideForm σ (P i) (P (i + 1)) (P k) = 0)
    (hak : along (P i) (P (i + 1)) (P a) < along (P i) (P (i + 1)) (P k))
    (hkb : along (P i) (P (i + 1)) (P k) < along (P i) (P (i + 1)) (P b)) :
    sideForm σ (P i) (P (i + 1)) (P (k + 1)) = 0 := by
  have key : ∀ y, sideForm σ (P i) (P (i + 1)) (P y) = 0 →
      σ * det2 (P (k + 1) - P k) (P y - P k) *
          (((P (i + 1)).1 - (P i).1) ^ 2 + ((P (i + 1)).2 - (P i).2) ^ 2) =
        σ * det2 (P (k + 1) - P k) (P (i + 1) - P i) *
          (along (P i) (P (i + 1)) (P y) - along (P i) (P (i + 1)) (P k)) := fun y hy => by
    simp only [sideForm_apply, det2, along, Prod.fst_sub, Prod.snd_sub] at hy hk ⊢
    linear_combination (((P (k + 1)).1 - (P k).1) * ((P (i + 1)).1 - (P i).1) +
      ((P (k + 1)).2 - (P k).2) * ((P (i + 1)).2 - (P i).2)) * (hy - hk)
  have hq : 0 ≤ ((P (i + 1)).1 - (P i).1) ^ 2 + ((P (i + 1)).2 - (P i).2) ^ 2 := by positivity
  have h₁ := mul_nonneg (h.side k a) hq
  have h₂ := mul_nonneg (h.side k b) hq
  rw [key a ha] at h₁
  rw [key b hb] at h₂
  have h₀ : σ * det2 (P (k + 1) - P k) (P (i + 1) - P i) = 0 :=
    le_antisymm (nonpos_of_mul_nonneg_left h₁ (sub_neg.2 hak))
      (nonneg_of_mul_nonneg_left h₂ (sub_pos.2 hkb))
  simp only [sideForm_apply, det2, Prod.fst_sub, Prod.snd_sub] at hk h₀ ⊢
  linear_combination hk - h₀

/-- Sides on one line run the same way. -/
private theorem along_lt (i : Fin n) {m : Fin n} (hm : sideForm σ (P i) (P (i + 1)) (P m) = 0)
    (hm' : sideForm σ (P i) (P (i + 1)) (P (m + 1)) = 0) :
    along (P i) (P (i + 1)) (P m) < along (P i) (P (i + 1)) (P (m + 1)) := by
  have hC := h.sideForm_centre_pos i
  have hC' := h.sideForm_centre_pos m
  have key : sideForm σ (P m) (P (m + 1)) C *
      (((P (i + 1)).1 - (P i).1) ^ 2 + ((P (i + 1)).2 - (P i).2) ^ 2) =
      (along (P i) (P (i + 1)) (P (m + 1)) - along (P i) (P (i + 1)) (P m)) *
        sideForm σ (P i) (P (i + 1)) C := by
    simp only [sideForm_apply, det2, along, Prod.fst_sub, Prod.snd_sub] at hm hm' ⊢
    linear_combination (((P (i + 1)).1 - (P i).1) * (C.1 - (P (m + 1)).1) +
        ((P (i + 1)).2 - (P i).2) * (C.2 - (P (m + 1)).2)) * hm -
      (((P (i + 1)).1 - (P i).1) * (C.1 - (P m).1) +
        ((P (i + 1)).2 - (P i).2) * (C.2 - (P m).2)) * hm'
  rcases le_or_gt (along (P i) (P (i + 1)) (P (m + 1))) (along (P i) (P (i + 1)) (P m)) with
    hle | hlt
  · exfalso
    rcases (add_nonneg (sq_nonneg ((P (i + 1)).1 - (P i).1))
        (sq_nonneg ((P (i + 1)).2 - (P i).2))).lt_or_eq with hq | hq
    · nlinarith [mul_pos hC' hq]
    · obtain ⟨e₁, e₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hq.symm
      simp only [sideForm_apply, det2, Prod.fst_sub, Prod.snd_sub,
        (pow_eq_zero_iff two_ne_zero).1 e₁, (pow_eq_zero_iff two_ne_zero).1 e₂] at hC
      simp at hC
  · exact hlt

/-- Points on the line of a side at one position are one point. -/
private theorem eq_of_along_eq (i : Fin n) {a b : Fin n}
    (ha : sideForm σ (P i) (P (i + 1)) (P a) = 0) (hb : sideForm σ (P i) (P (i + 1)) (P b) = 0)
    (he : along (P i) (P (i + 1)) (P a) = along (P i) (P (i + 1)) (P b)) : a = b := by
  have hlt := h.along_lt i (m := i) (sideForm_left _ _ _) (sideForm_right _ _ _)
  have hσ : σ ≠ 0 := fun e => by simpa [e] using h.turn i
  simp only [sideForm_apply, det2, along, Prod.fst_sub, Prod.snd_sub, mul_eq_zero,
    or_iff_right hσ] at ha hb he hlt
  have hq : 0 < ((P (i + 1)).1 - (P i).1) ^ 2 + ((P (i + 1)).2 - (P i).2) ^ 2 := by nlinarith
  refine h.injective (Prod.ext (mul_right_cancel₀ hq.ne' ?_) (mul_right_cancel₀ hq.ne' ?_))
  · linear_combination ((P (i + 1)).1 - (P i).1) * he -
      ((P (i + 1)).2 - (P i).2) * (ha - hb)
  · linear_combination ((P (i + 1)).2 - (P i).2) * he +
      ((P (i + 1)).1 - (P i).1) * (ha - hb)

/-- No point of the polygon is strictly inside a side on the line of a side. -/
theorem no_skip (i : Fin n) {m x : Fin n} (hm : sideForm σ (P i) (P (i + 1)) (P m) = 0)
    (hm' : sideForm σ (P i) (P (i + 1)) (P (m + 1)) = 0)
    (hx : sideForm σ (P i) (P (i + 1)) (P x) = 0) :
    ¬(along (P i) (P (i + 1)) (P m) < along (P i) (P (i + 1)) (P x) ∧
      along (P i) (P (i + 1)) (P x) < along (P i) (P (i + 1)) (P (m + 1))) := by
  classical
  set g := sideForm σ (P i) (P (i + 1))
  set t := fun y => along (P i) (P (i + 1)) (P y)
  intro hbad
  let bad : Finset (Fin n) := Finset.univ.filter fun y => g (P y) = 0 ∧
    ∃ a, g (P a) = 0 ∧ g (P (a + 1)) = 0 ∧ t a < t y ∧ t y < t (a + 1)
  have hx' : x ∈ bad := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, m, hm, hm', hbad⟩
  obtain ⟨y, hy, hmax⟩ := bad.exists_max_image t ⟨x, hx'⟩
  obtain ⟨-, hgy, a, ha, ha', hay, hya⟩ := Finset.mem_filter.1 hy
  have hy1 : g (P (y + 1)) = 0 := h.succ_of_between i ha ha' hgy hay hya
  have hinc : t y < t (y + 1) := h.along_lt i hgy hy1
  rcases lt_trichotomy (t (y + 1)) (t (a + 1)) with hlt | heq | hgt
  · exact absurd (hmax (y + 1) (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hy1, a, ha, ha', hay.trans hinc, hlt⟩)) hinc.not_ge
  · obtain rfl := add_right_cancel (h.eq_of_along_eq i hy1 ha' heq)
    exact lt_irrefl _ hay
  · exact absurd (hmax (a + 1) (Finset.mem_filter.2
      ⟨Finset.mem_univ _, ha', y, hgy, hy1, hya, hgt⟩)) hya.not_ge

/-- A point of the polygon seen along a ray into a triangle and at the distance of its far side is
a corner of it. -/
private theorem eq_of_spoke {i k : Fin n} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hpos : 0 < u + v)
    (e : u • (P i - C) + v • (P (i + 1) - C) = (u + v) • (P k - C)) : k = i ∨ k = i + 1 := by
  have e₁ := congrArg Prod.fst e
  have e₂ := congrArg Prod.snd e
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul] at e₁ e₂
  rcases hu.eq_or_lt with rfl | hu
  · exact Or.inr (h.injective (Prod.ext (mul_left_cancel₀ hpos.ne' (by linarith))
      (mul_left_cancel₀ hpos.ne' (by linarith))))
  rcases hv.eq_or_lt with rfl | hv
  · exact Or.inl (h.injective (Prod.ext (mul_left_cancel₀ hpos.ne' (by linarith))
      (mul_left_cancel₀ hpos.ne' (by linarith))))
  have h₀ : sideForm σ (P i) (P (i + 1)) (P i) = 0 := sideForm_left _ _ _
  have h₁ : sideForm σ (P i) (P (i + 1)) (P (i + 1)) = 0 := sideForm_right _ _ _
  have hk : sideForm σ (P i) (P (i + 1)) (P k) = 0 := by
    simp only [sideForm_apply, det2, Prod.fst_sub, Prod.snd_sub]
    refine mul_left_cancel₀ hpos.ne' (Eq.trans ?_ (mul_zero _).symm)
    linear_combination σ * ((P (i + 1)).2 - (P i).2) * e₁ - σ * ((P (i + 1)).1 - (P i).1) * e₂
  have hlt := h.along_lt i h₀ h₁
  have ht : (u + v) * along (P i) (P (i + 1)) (P k) =
      u * along (P i) (P (i + 1)) (P i) + v * along (P i) (P (i + 1)) (P (i + 1)) := by
    simp only [along]
    linear_combination -((P (i + 1)).1 - (P i).1) * e₁ - ((P (i + 1)).2 - (P i).2) * e₂
  exact absurd ⟨by nlinarith, by nlinarith⟩ (h.no_skip i h₀ h₁ hk)

/-- A point on a spoke common to two triangles is in the hull of their common corners. -/
private theorem mem_of_spoke {i j k : Fin n} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ 1) (hk : k = j ∨ k = j + 1)
    (e : u • (P i - C) + v • (P (i + 1) - C) = (u + v) • (P k - C)) :
    C + u • (P i - C) + v • (P (i + 1) - C) ∈ convexHull ℝ
      (Set.range ![P i, P (i + 1), C] ∩ Set.range ![P j, P (j + 1), C]) := by
  rw [add_assoc, e, range_triangle, range_triangle]
  rcases (add_nonneg hu hv).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact subset_convexHull ℝ _ (by simp)
  have hki := h.eq_of_spoke hu hv hpos e
  refine segment_subset_convexHull (x := C) (y := P k) ?_ ?_
    ⟨1 - (u + v), u + v, by linarith, hpos.le, by ring, by module⟩
  · simp
  · exact ⟨by rcases hki with rfl | rfl <;> simp, by rcases hk with rfl | rfl <;> simp⟩

/-- The distances of a common point of two triangles from the centre, measured by their far sides,
agree, and the far side of the first passes through the corners of the second that carry it. -/
private theorem coeff_le {i j : Fin n} {u v u' v' : ℝ} (hu' : 0 ≤ u') (hv' : 0 ≤ v')
    (e : C + u • (P i - C) + v • (P (i + 1) - C) = C + u' • (P j - C) + v' • (P (j + 1) - C)) :
    u + v ≤ u' + v' ∧ (u + v = u' + v' → u' * sideForm σ (P i) (P (i + 1)) (P j) = 0 ∧
      v' * sideForm σ (P i) (P (i + 1)) (P (j + 1)) = 0) := by
  have hf := congrArg (sideForm σ (P i) (P (i + 1))) e
  rw [sideForm_combination, sideForm_combination, sideForm_left, sideForm_right] at hf
  have hC := h.sideForm_centre_pos i
  have hj := mul_nonneg hu' (h.sideForm_nonneg i j)
  have hj' := mul_nonneg hv' (h.sideForm_nonneg i (j + 1))
  refine ⟨?_, fun he => ?_⟩
  · by_contra hlt
    nlinarith
  · have : (1 - u - v) = (1 - u' - v') := by linarith
    rw [this] at hf
    constructor <;> linarith

/-- Two triangles of a convex fan meet in what their common corners span. -/
theorem fan_inter (i j : Fin n) :
    convexHull ℝ (Set.range ![P i, P (i + 1), C]) ∩ convexHull ℝ (Set.range ![P j, P (j + 1), C]) ⊆
      convexHull ℝ (Set.range ![P i, P (i + 1), C] ∩ Set.range ![P j, P (j + 1), C]) := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨u, v, hu, hv, huv, e⟩ := exists_coeff_of_mem_triangle hx
  obtain ⟨u', v', hu', hv', huv', e'⟩ := exists_coeff_of_mem_triangle hx'
  have ee := e.symm.trans e'
  obtain ⟨hle, hzero⟩ := h.coeff_le hu' hv' ee
  have hs : u + v = u' + v' := le_antisymm hle (h.coeff_le hu hv ee.symm).1
  obtain ⟨hzj, hzj'⟩ := hzero hs
  have ev : u • (P i - C) + v • (P (i + 1) - C) = u' • (P j - C) + v' • (P (j + 1) - C) :=
    add_left_cancel (a := C) (by rw [← add_assoc, ← add_assoc, ee])
  rcases hu.eq_or_lt with rfl | hu
  · rw [Set.inter_comm, e']
    refine h.mem_of_spoke hu' hv' huv' (k := i + 1) (Or.inr rfl) ?_
    rw [← ev, ← hs, zero_smul, zero_add, zero_add]
  rcases hv.eq_or_lt with rfl | hv
  · rw [Set.inter_comm, e']
    refine h.mem_of_spoke hu' hv' huv' (k := i) (Or.inl rfl) ?_
    rw [← ev, ← hs, zero_smul, add_zero, add_zero]
  rcases hu'.eq_or_lt with rfl | hu'
  · rw [e]
    refine h.mem_of_spoke hu.le hv.le huv (k := j + 1) (Or.inr rfl) ?_
    rw [ev, hs, zero_smul, zero_add, zero_add]
  rcases hv'.eq_or_lt with rfl | hv'
  · rw [e]
    refine h.mem_of_spoke hu.le hv.le huv (k := j) (Or.inl rfl) ?_
    rw [ev, hs, zero_smul, add_zero, add_zero]
  have h₀ : sideForm σ (P i) (P (i + 1)) (P i) = 0 := sideForm_left _ _ _
  have h₁ : sideForm σ (P i) (P (i + 1)) (P (i + 1)) = 0 := sideForm_right _ _ _
  have hj : sideForm σ (P i) (P (i + 1)) (P j) = 0 := (mul_eq_zero.1 hzj).resolve_left hu'.ne'
  have hj' : sideForm σ (P i) (P (i + 1)) (P (j + 1)) = 0 :=
    (mul_eq_zero.1 hzj').resolve_left hv'.ne'
  set t := along (P i) (P (i + 1))
  have ht : u * t (P i) + v * t (P (i + 1)) = u' * t (P j) + v' * t (P (j + 1)) := by
    have e₁ := congrArg Prod.fst ev
    have e₂ := congrArg Prod.snd ev
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul] at e₁ e₂
    simp only [t, along]
    linear_combination ((P (i + 1)).1 - (P i).1) * e₁ + ((P (i + 1)).2 - (P i).2) * e₂ +
      (((P (i + 1)).1 - (P i).1) * (C.1 - (P i).1) +
        ((P (i + 1)).2 - (P i).2) * (C.2 - (P i).2)) * hs
  have hi : t (P i) < t (P (i + 1)) := h.along_lt i h₀ h₁
  have hjt : t (P j) < t (P (j + 1)) := h.along_lt i hj hj'
  rcases lt_trichotomy (t (P i)) (t (P j)) with hlt | heq | hgt
  · refine absurd ⟨hlt, lt_of_not_ge fun hge => ?_⟩ (h.no_skip i h₀ h₁ hj)
    linarith [mul_pos hu (sub_pos.2 hlt), mul_pos hv' (sub_pos.2 hjt),
      (mul_nonneg hv.le (sub_nonneg.2 hge) : 0 ≤ v * (t (P j) - t (P (i + 1)))),
      congrArg (fun r => r * t (P j)) hs]
  · obtain rfl := h.eq_of_along_eq i h₀ hj heq
    rw [Set.inter_self]
    exact hx
  · refine absurd ⟨hgt, lt_of_not_ge fun hge => ?_⟩ (h.no_skip i hj hj' h₀)
    linarith [mul_pos hu' (sub_pos.2 hgt), mul_pos hv (sub_pos.2 hi),
      (mul_nonneg hv'.le (sub_nonneg.2 hge) : 0 ≤ v' * (t (P i) - t (P (j + 1)))),
      congrArg (fun r => r * t (P i)) hs]

/-- A triangle of a convex fan meets a side in their common corners. -/
theorem fan_side (i j : Fin n) {x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ (Set.range ![P i, P (i + 1), C]))
    (hx' : x ∈ segment ℝ (P j) (P (j + 1))) :
    x ∈ convexHull ℝ (Set.range ![P i, P (i + 1), C] ∩ {P j, P (j + 1)}) := by
  set f := sideForm σ (P j) (P (j + 1))
  have h₁ : f (P j) = 0 := sideForm_left _ _ _
  have h₂ : f (P (j + 1)) = 0 := sideForm_right _ _ _
  have h₃ : 0 < f C := h.sideForm_centre_pos j
  have hfx : f x = 0 := by
    have := Set.mem_image_of_mem f hx'
    rw [image_segment, h₁, h₂, segment_same] at this
    simpa using this
  have hseg : x ∈ convexHull ℝ (Set.range ![P j, P (j + 1), C]) :=
    segment_subset_convexHull (by simp) (by simp) hx'
  have hK := mem_convexHull_face f ?_ (h.fan_inter i j ⟨hx, hseg⟩) hfx
  · refine convexHull_mono ?_ hK
    rw [range_triangle (P j)]
    rintro y ⟨⟨hy, rfl | rfl | rfl⟩, hy0⟩
    · exact ⟨hy, Or.inl rfl⟩
    · exact ⟨hy, Or.inr rfl⟩
    · exact absurd hy0 h₃.ne'
  · rw [range_triangle (P j)]
    rintro y ⟨-, rfl | rfl | rfl⟩
    exacts [h₁.ge, h₂.ge, h₃.le]

/-- A corner of the polygon in a triangle of its fan is a corner of the triangle. -/
theorem fan_corner (i k : Fin n) (hx : P k ∈ convexHull ℝ (Set.range ![P i, P (i + 1), C])) :
    P k ∈ Set.range ![P i, P (i + 1), C] :=
  (mem_of_mem_convexHull_pair Set.inter_subset_right (Or.inl rfl)
    (h.fan_side i k hx (left_mem_segment ℝ _ _))).1

/-- The triangles of a convex fan are not degenerate. -/
theorem fan_affineIndependent (i : Fin n) : AffineIndependent ℝ ![P i, P (i + 1), C] :=
  triangle_affineIndependent fun e => by simpa [e] using h.turn i

end IsConvexFan

end GlFoam
