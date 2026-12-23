/-
Polygons as strands of configurations.
-/
import Canon.Lemmas.LinkHomotopy.Config
import Canon.Lemmas.LinkHomotopy.Polygon

/-!
# Polygons as strands

A polygon from a point below the top face to a point of the top face whose vertices have
intermediate heights is strictly between the faces at interior times, so it is admissible as a
strand of a configuration.  Fine polygons through points of the open cylinder approximate every
path of the cylinder.

## Main results

* `LinkHomotopy.poly_height_mem`: the heights of such a polygon.
* `LinkHomotopy.nonempty_ball_inter_inner`: every ball around a point of the cylinder meets the
  open cylinder.
-/

open Set DiscStringLink
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

/-- The height along a segment path. -/
theorem segment_height (a b : ℂ × ℝ) (t : I) :
    (Path.segment a b t).2 = (1 - (t : ℝ)) * a.2 + t * b.2 := by
  simp [Path.segment_apply, AffineMap.lineMap_apply_module]

/-- A polygon with vertices of intermediate heights is strictly between the faces at interior
times. -/
theorem poly_height_mem : ∀ {a : ℂ × ℝ} {l : List (ℂ × ℝ)} {b : ℂ × ℝ}, a.2 ∈ Ico (0 : ℝ) 1 →
    b.2 = 1 → (∀ v ∈ l, v.2 ∈ Ioo (0 : ℝ) 1) →
    ∀ t : I, t ≠ 1 → (t ≠ 0 ∨ 0 < a.2) → (poly a l b t).2 ∈ Ioo (0 : ℝ) 1
  | a, [], b, ha, hb, _, t, ht1, h0 => by
    rw [poly, segment_height, hb]
    have : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => ht1 (Subtype.ext e)
    have ht0 := t.2.1
    refine ⟨?_, by nlinarith [ha.2]⟩
    rcases h0 with h | h
    · have : (0 : ℝ) < t := lt_of_le_of_ne ht0 fun e => h (Subtype.ext e.symm)
      nlinarith [ha.1]
    · nlinarith [ha.1]
  | a, v :: l, b, ha, hb, hl, t, ht1, h0 => by
    have hv := hl v (by simp)
    rw [poly, Path.trans_apply]
    split_ifs with h
    · rw [segment_height]
      show (1 - 2 * (t : ℝ)) * a.2 + 2 * (t : ℝ) * v.2 ∈ Ioo (0 : ℝ) 1
      have ht0 := t.2.1
      have hu := mul_nonneg (sub_nonneg.2 (show 2 * (t : ℝ) ≤ 1 by linarith)) ha.1
      have hu' := mul_nonneg (sub_nonneg.2 (show 2 * (t : ℝ) ≤ 1 by linarith)) (sub_nonneg.2 ha.2.le)
      rcases ht0.eq_or_lt with e | htp
      · rw [← e]
        simp only [mul_zero, sub_zero, one_mul, zero_mul, add_zero]
        exact ⟨(h0.resolve_left (fun h' => h' (Subtype.ext e.symm))), ha.2⟩
      · have h1 := mul_pos (mul_pos two_pos htp) hv.1
        have h2 := mul_pos (mul_pos two_pos htp) (sub_pos.2 hv.2)
        exact ⟨by linarith, by linarith⟩
    · refine poly_height_mem ⟨hv.1.le, hv.2⟩ hb (fun w hw => hl w (List.mem_cons_of_mem _ hw)) _
        (fun e => ht1 (Subtype.ext ?_)) (Or.inr hv.1)
      have := congrArg Subtype.val e
      simp at this
      show (t : ℝ) = 1
      linarith

/-- The heights of a polygon from the bottom face to the top face through inner points. -/
theorem poly_height_mem_of_inner {x y : ℂ} {l : List (ℂ × ℝ)} (hl : ∀ v ∈ l, v ∈ innerCylinder)
    (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) : (poly (x, (0 : ℝ)) l (y, 1) t).2 ∈ Ioo (0 : ℝ) 1 :=
  poly_height_mem (a := ((x, 0) : ℂ × ℝ)) ⟨le_rfl, zero_lt_one⟩ rfl (fun v hv => (hl v hv).2) t h1
    (Or.inl h0)

/-- Every ball around a point of the cylinder meets the open cylinder. -/
theorem nonempty_ball_inter_inner {x : ℂ × ℝ} (hx : x ∈ cylinder) {r : ℝ} (hr : 0 < r) :
    (Metric.ball x r ∩ innerCylinder).Nonempty := by
  have h : x ∈ closure innerCylinder := by
    rw [innerCylinder, closure_prod_eq, closure_ball _ one_ne_zero, closure_Ioo zero_ne_one]
    exact hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 h r hr
  exact ⟨y, Metric.mem_ball'.2 hxy, hy⟩

end LinkHomotopy
