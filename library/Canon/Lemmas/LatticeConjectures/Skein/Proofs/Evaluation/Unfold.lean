/-
The coordinates of the box at a vertex.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Fold
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The coordinates of the box at a vertex

The depth and the place of a point of the plane of `LatticeConjectures.Skein.foldPoint`, given by
its offset from the centre `(0, 3 / 8)`. The place is read from the tangent of half the angle, so it
is smooth off the half line on the negative side of the first offset.

## Main definitions

* `LatticeConjectures.Skein.offsetRadius`: the distance of an offset from the axis.
* `LatticeConjectures.Skein.unfoldDepth`, `LatticeConjectures.Skein.unfoldPlace`: the depth and the
  place of an offset.

## Main results

* `LatticeConjectures.Skein.foldPoint_unfold`: they invert the polar coordinates.
* `LatticeConjectures.Skein.hasDerivAt_unfoldPlace`: the place grows with the moment.
* `LatticeConjectures.Skein.foldPoint_between`: points between an offset and the middle circle.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

/-- The distance of an offset from the axis. -/
def offsetRadius (o : ℝ × ℝ) : ℝ :=
  √(o.1 ^ 2 + o.2 ^ 2)

/-- The depth in the box of an offset from the axis. -/
def unfoldDepth (o : ℝ × ℝ) : ℝ :=
  1 / 2 - log (8 / 3 * offsetRadius o)

/-- The place in the box of an offset from the axis. -/
def unfoldPlace (o : ℝ × ℝ) : ℝ :=
  1 / 2 + o.2 / (4 * (offsetRadius o + o.1))

variable {o : ℝ × ℝ}

/-- Off the negative half line the distance and the divisor of the tangent are positive. -/
theorem offsetRadius_pos (ho : o.2 ≠ 0 ∨ 0 < o.1) :
    0 < offsetRadius o ∧ 0 < offsetRadius o + o.1 := by
  have hsq : offsetRadius o ^ 2 = o.1 ^ 2 + o.2 ^ 2 := sq_sqrt (by positivity)
  have h0 : 0 ≤ offsetRadius o := sqrt_nonneg _
  rcases ho with h | h
  · have : 0 < o.2 ^ 2 := by positivity
    constructor <;> nlinarith
  · constructor <;> nlinarith

/-- **The coordinates invert the polar coordinates.** -/
theorem foldPoint_unfold (ho : o.2 ≠ 0 ∨ 0 < o.1) :
    foldPoint (unfoldDepth o) (unfoldPlace o) = (o.1, 3 / 8 + o.2) := by
  obtain ⟨h0, h1⟩ := offsetRadius_pos ho
  have hsq : offsetRadius o ^ 2 = o.1 ^ 2 + o.2 ^ 2 := sq_sqrt (by positivity)
  have hr : foldRadius (unfoldDepth o) = offsetRadius o := by
    rw [foldRadius, unfoldDepth, sub_sub_cancel, exp_log (by positivity)]
    ring
  set u := o.2 / (offsetRadius o + o.1) with hu
  have ha : foldAngle (unfoldPlace o) = 2 * arctan u := by
    rw [foldAngle, unfoldPlace, hu]
    congr 2
    field_simp
    ring
  have hc : cos (foldAngle (unfoldPlace o)) = (1 - u ^ 2) / (1 + u ^ 2) := by
    rw [ha, cos_two_mul, cos_sq_arctan]
    field_simp
    ring
  have hs : sin (foldAngle (unfoldPlace o)) = 2 * u / (1 + u ^ 2) := by
    rw [ha, sin_two_mul, mul_assoc, ← tan_mul_cos (x := arctan u) (cos_arctan_pos u).ne',
      tan_arctan, mul_assoc, ← sq, cos_sq_arctan]
    field_simp
  have hu2 : 1 + u ^ 2 = 2 * offsetRadius o / (offsetRadius o + o.1) := by
    rw [hu]
    field_simp
    linear_combination -hsq
  rw [foldPoint, hr, hc, hs, hu2, hu]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp
  · linear_combination hsq

/-- Along an offset the coordinates are smooth off the negative half line. -/
theorem contDiff_unfold {f : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ s, (f s).2 ≠ 0 ∨ 0 < (f s).1) :
    ContDiff ℝ ∞ (fun s => unfoldDepth (f s)) ∧ ContDiff ℝ ∞ fun s => unfoldPlace (f s) := by
  have hne : ∀ s, (f s).1 ^ 2 + (f s).2 ^ 2 ≠ 0 := fun s => by
    rcases h s with h | h <;> positivity
  have hr : ContDiff ℝ ∞ fun s => offsetRadius (f s) :=
    ((hf.fst.pow 2).add (hf.snd.pow 2)).sqrt hne
  exact ⟨contDiff_const.sub ((contDiff_const.mul hr).log fun s =>
      (mul_pos (by norm_num) (offsetRadius_pos (h s)).1).ne'),
    contDiff_const.add (hf.snd.div (contDiff_const.mul (hr.add hf.fst)) fun s =>
      (mul_pos (by norm_num) (offsetRadius_pos (h s)).2).ne')⟩

/-- Along an offset the place changes by the moment about the axis. -/
theorem hasDerivAt_unfoldPlace {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {s : ℝ} (hf : HasDerivAt f v s)
    (h : (f s).2 ≠ 0 ∨ 0 < (f s).1) :
    HasDerivAt (fun s => unfoldPlace (f s)) (((f s).1 * v.2 - (f s).2 * v.1) /
      (4 * offsetRadius (f s) * (offsetRadius (f s) + (f s).1))) s := by
  obtain ⟨h0, h1⟩ := offsetRadius_pos h
  have hsq : offsetRadius (f s) ^ 2 = (f s).1 ^ 2 + (f s).2 ^ 2 := sq_sqrt (by positivity)
  have hx : HasDerivAt (fun t => (f t).1) v.1 s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := f s)).comp_hasDerivAt s hf
  have hy : HasDerivAt (fun t => (f t).2) v.2 s :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := f s)).comp_hasDerivAt s hf
  have hr : HasDerivAt (fun t => offsetRadius (f t))
      (((f s).1 * v.1 + (f s).2 * v.2) / offsetRadius (f s)) s := by
    refine (((hx.pow 2).add (hy.pow 2)).sqrt (fun e => h0.ne' ?_)).congr_deriv ?_
    · rw [offsetRadius]
      exact sqrt_eq_zero'.2 (le_of_eq e)
    · rw [offsetRadius]
      field_simp
      norm_num
      ring
  refine ((hy.div ((hr.add hx).const_mul 4) (mul_pos (by norm_num) h1).ne').const_add
    (1 / 2)).congr_deriv ?_
  simp only [Pi.add_apply]
  field_simp
  linear_combination v.2 * hsq

/-- Between the depth of an offset and the middle plane the box stays between the offset and the
middle circle on its ray. -/
theorem foldPoint_between (ho : o.2 ≠ 0 ∨ 0 < o.1) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (foldPoint ((1 - a) * unfoldDepth o + a / 2) (unfoldPlace o)).1 ∈
        Icc (min o.1 (-(3 / 8))) (max o.1 (3 / 8)) ∧
      |(foldPoint ((1 - a) * unfoldDepth o + a / 2) (unfoldPlace o)).2 - 3 / 8| ≤
        max |o.2| (3 / 8) := by
  set W := unfoldDepth o
  set θ := foldAngle (unfoldPlace o)
  set w := (1 - a) * W + a / 2
  obtain ⟨e1, e2⟩ := Prod.mk.inj (foldPoint_unfold ho)
  replace e2 : foldRadius W * sin θ = o.2 := add_left_cancel e2
  have hanti : ∀ {x y : ℝ}, x ≤ y → foldRadius y ≤ foldRadius x := fun {x y} hxy =>
    mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by norm_num)
  have hhalf : foldRadius (1 / 2) = 3 / 8 := by simp [foldRadius]
  have h0 := foldRadius_pos w
  have hle : foldRadius w ≤ max (foldRadius W) (3 / 8) := by
    rcases le_total W (1 / 2) with h | h
    · exact (hanti (show W ≤ (1 - a) * W + a / 2 by
        nlinarith [mul_nonneg ha.1 (sub_nonneg.2 h)])).trans (le_max_left _ _)
    · exact ((hanti (show (1 / 2 : ℝ) ≤ (1 - a) * W + a / 2 by
        nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 h)])).trans_eq hhalf).trans
        (le_max_right _ _)
  simp only [foldPoint, add_sub_cancel_left, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases le_total (cos θ) 0 with h | h
    · refine le_trans ?_ (mul_le_mul_of_nonpos_right hle h)
      rcases le_total (foldRadius W) (3 / 8) with h' | h'
      · rw [max_eq_right h']
        exact (min_le_right _ _).trans (by nlinarith [neg_one_le_cos θ])
      · rw [max_eq_left h', e1]
        exact min_le_left _ _
    · exact (min_le_right _ _).trans (le_trans (by norm_num) (mul_nonneg h0.le h))
  · rcases le_total (cos θ) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos h0.le h).trans
        (le_trans (by norm_num) (le_max_right _ _))
    · refine le_trans (mul_le_mul_of_nonneg_right hle h) ?_
      rcases le_total (foldRadius W) (3 / 8) with h' | h'
      · rw [max_eq_right h']
        exact le_trans (by nlinarith [cos_le_one θ]) (le_max_right _ _)
      · rw [max_eq_left h', e1]
        exact le_max_left _ _
  · rw [abs_mul, abs_of_pos h0]
    refine le_trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _)) ?_
    rcases le_total (foldRadius W) (3 / 8) with h' | h'
    · rw [max_eq_right h']
      exact le_trans (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one θ)) (le_max_right _ _)
    · rw [max_eq_left h', ← e2, abs_mul, abs_of_pos (foldRadius_pos W)]
      exact le_max_left _ _

end LatticeConjectures.Skein
