/-
A string link over one point that bulges out in the upper half of the cylinder.
-/
import Canon.Lemmas.Knot.DiscStringLink.Twist

/-!
# A strand with a bulge

The strand rises at unit speed over the disc.  It is vertical in the lower half of the cylinder and
leaves its point in the upper half.
-/

open scoped ContDiff

noncomputable section

namespace DiscStringLink

/-- The origin, as a family of one point of the open disc. -/
def originPts : Fin 1 ↪ openDisc :=
  ⟨fun _ => discPt 0 (by simp), fun i j _ => Subsingleton.elim i j⟩

/-- The distance of the strand with the bulge from its point at the height `t`. -/
def bulge (t : ℝ) : ℝ :=
  1 / 2 * (Real.smoothTransition (8 * t - 4) * Real.smoothTransition (6 - 8 * t))

theorem contDiff_bulge : ContDiff ℝ ∞ bulge :=
  contDiff_const.mul ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem norm_bulge_lt (t : ℝ) : ‖(bulge t : ℂ)‖ < 1 := by
  have h0 := Real.smoothTransition.nonneg (8 * t - 4)
  have h1 := Real.smoothTransition.le_one (8 * t - 4)
  have h2 := Real.smoothTransition.nonneg (6 - 8 * t)
  have h3 := Real.smoothTransition.le_one (6 - 8 * t)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold bulge; positivity), bulge]
  nlinarith [mul_le_one₀ h1 h2 h3]

theorem bulge_of_ends {t : ℝ} (h : t ≤ 1 / 2 ∨ 3 / 4 ≤ t) : bulge t = 0 := by
  rcases h with h | h
  · rw [bulge, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero]
  · rw [bulge, Real.smoothTransition.zero_of_nonpos (x := 6 - 8 * t) (by linarith), mul_zero,
      mul_zero]

theorem bulge_pos : 0 < bulge (5 / 8) := by
  have h := Real.smoothTransition.pos_of_pos (x := 1) one_pos
  rw [bulge, show (8 * (5 / 8) - 4 : ℝ) = 1 by norm_num, show (6 - 8 * (5 / 8) : ℝ) = 1 by norm_num]
  positivity

/-- The string link over the origin whose strand bulges out in the upper half of the cylinder. -/
def bulged : DiscStringLink originPts :=
  ofHorizontal originPts (fun _ t => discPt (bulge t) (norm_bulge_lt t))
    (fun _ => Complex.ofRealCLM.contDiff.comp contDiff_bulge)
    (fun _ t h => Subtype.ext (by
      change (bulge t : ℂ) = 0
      rw [bulge_of_ends (h.imp (fun h => by linarith) id), Complex.ofReal_zero]))
    fun i j _ _ => Subsingleton.elim i j

end DiscStringLink
