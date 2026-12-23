/-
The tube of a handle slide in the box of the slide.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.SlideDrawing
import Canon.Lemmas.FurtherNotions.KirbySlide.BoxFrames

/-!
# The tube in the box of a slide

In the upright box of a handle slide the tube round the second component is drawn as a straight
upright tube.

## Main result

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.drawn_eq_slidePoint`.
-/

open Set FurtherNotions.KirbySlide

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide

variable {s t : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide}

/-- The tube of a slide is straight and upright in the box of the slide. -/
theorem drawn_eq_slidePoint {q : ℝ × ℝ × ℝ} (h1 : |q.1| ≤ 1) (h2 : q.2.1 ∈ Icc (-1 / 4 : ℝ) (7 / 4))
    {n : ℤ} (h3 : |q.2.2 - n| ≤ 139 / 1100) : S.drawn q =
      slidePoint S.centre S.scale (q.1 + 1 / 2, 3 / 8 + q.2.1 / 2, 1 / 2 + 4 * (q.2.2 - n)) := by
  have h4 : Function.Periodic (fun s => slideTube (s, 3 / 4 - q.2.1)) 1 := fun s =>
    slideTube_add_one s _
  have h5 : slideTube (q.2.2, 3 / 4 - q.2.1) =
      slidePlane (q.1 + 1 / 2, 3 / 8 + q.2.1 / 2, 1 / 2 + 4 * (q.2.2 - n)) := by
    have h6 : slideTube (q.2.2 - n, 3 / 4 - q.2.1) = slideTube (q.2.2, 3 / 4 - q.2.1) := by
      simpa using h4.sub_int_mul_eq n (x := q.2.2)
    rw [← h6, slideTube_of_abs_le (h3.trans (by norm_num)) (by linarith [h2.2])
      (by linarith [h2.1])]
    refine Complex.ext ?_ ?_ <;> simp [slidePlane] <;> ring
  have h6 : (slideTube (q.2.2, 3 / 4 - q.2.1), q.1) ∈ slideBox := by
    rw [h5]
    refine ⟨abs_le.2 ⟨?_, ?_⟩, ?_, h1⟩
    · show -(3 / 4) ≤ 3 / 8 + q.2.1 / 2 - 1 / 2
      linarith [h2.1]
    · show 3 / 8 + q.2.1 / 2 - 1 / 2 ≤ 3 / 4
      linarith [h2.2]
    · show |11 / 20 * (1 / 2 + 4 * (q.2.2 - n) - 1 / 2)| ≤ 139 / 500
      rw [add_sub_cancel_left, ← mul_assoc, abs_mul, abs_of_pos (by norm_num)]
      linarith
  rw [← eq_drawn (S.mem_cut _ h6) (S.mem_trace _ h6), h5, slidePoint, add_sub_cancel_right]

end FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide
