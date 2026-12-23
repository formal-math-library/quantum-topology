/-
The diamond pushed along the first axis.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.FoamCategories.Lasagna.DrawnCurves

/-!
# A diamond that moves

The diamond is pushed five to the right in the middle third of the unit interval.

## Main results

* `FoamCat.MovingDiamond.push`: the isotopy.
* `FoamCat.MovingDiamond.target`: the diamond after it.
-/

open GlFoam Set
open FoamCat.DrawnCurves (clampUnit)

noncomputable section

namespace FoamCat.MovingDiamond

/-- The vector of the translation. -/
def offset : ℝ × ℝ := (5, 0)

/-- The part of the translation done at a time: none up to one third, all of it from two thirds. -/
def progress (t : ℝ) : ℝ := clampUnit (3 * t - 1)

theorem progress_of_le {t : ℝ} (h : t ≤ 1 / 3) : progress t = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem progress_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : progress t = 1 := by
  rw [progress, clampUnit, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem progress_of_mem {t : ℝ} (h : t ∈ Icc (1 / 3 : ℝ) (2 / 3)) : progress t = 3 * t - 1 := by
  rw [progress, clampUnit, min_eq_right (by linarith [h.2]), max_eq_right (by linarith [h.1])]

/-- The isotopy: the plane pushed along the offset. -/
def push : PlaneIsotopy :=
  ⟨fun t => Homeomorph.addRight (progress t • offset), continuous_snd.add
    ((DrawnCurves.continuous_clampUnit.comp
      ((continuous_const.mul continuous_fst).sub continuous_const)).smul continuous_const),
    fun x => show x + progress 0 • offset = x by rw [progress_of_le (by norm_num)]; simp⟩

theorem push_apply (t : ℝ) (x : ℝ × ℝ) : push.toFun t x = x + progress t • offset := rfl

/-- The diamond after the translation. -/
abbrev target : DrawnDiagram where
  numEdges := 4
  tail e := DrawnCurves.corner e + offset
  head e := DrawnCurves.corner (e + 1) + offset
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := by
    simpa using (DrawnCurves.diamond true 1 one_pos).tail_ne_head e
  existsUnique_next e := by
    simpa using (DrawnCurves.diamond true 1 one_pos).existsUnique_next e
  existsUnique_prev e := by
    simpa using (DrawnCurves.diamond true 1 one_pos).existsUnique_prev e
  colour_next _ _ _ := rfl
  numCrossings := 0
  overEdge := Fin.elim0
  underEdge := Fin.elim0
  crossing_injective x := x.elim (fun c => c.elim0) fun c => c.elim0
  crosses c := c.elim0
  meet e e' h _ := by
    rintro x ⟨hx, hx'⟩
    have key : ∀ a b : ℝ × ℝ, x ∈ segment ℝ (a + offset) (b + offset) →
        x - offset ∈ segment ℝ a b := by
      intro a b hab
      rw [← mem_segment_translate ℝ offset]
      simpa [add_comm] using hab
    have h0 := (DrawnCurves.diamond true 1 one_pos).meet e e' h (fun c => c.elim0)
      ⟨by simpa using key _ _ hx, by simpa using key _ _ hx'⟩
    simpa [sub_eq_iff_eq_add] using h0
  quad_edge c := c.elim0
  quad_quad c := c.elim0

end FoamCat.MovingDiamond
