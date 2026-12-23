/-
The standard pictures of a skein triple lie in the standard ball.
-/
import Canon.Knot.SkeinTriple
import Canon.Lemmas.Skein.Pictures

/-!
# The standard pictures of a skein triple lie in the standard ball

The two strands of the standard positive crossing of `ℝ³` (`Knot.overArc`, `Knot.underArc`) lie,
for parameters in `[-3, 3]`, in the standard ball, and the reflection in the plane `z = 0`
(`Knot.mirrorMap`) is an involution which maps the standard ball to itself.

## Main results

* `Knot.overArc_mem_standardBall`, `Knot.underArc_mem_standardBall`: the two strands.
* `Knot.mirrorMap_mem_standardBall`, `Knot.mirrorMap_mirrorMap`: the reflection.
-/

open Set

namespace Knot

/-- The part `t ∈ [-3, 3]` of the upper strand of the standard crossing lies in the standard
ball. -/
theorem overArc_mem_standardBall {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) :
    overArc t ∈ Skein.standardBall := by
  rw [Skein.mem_standardBall_iff]
  simp only [overArc, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨abs_le.2 ⟨ht.1, ht.2⟩, by norm_num, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [Skein.hill_nonneg t]
  · linarith [Skein.hill_le_one t]

/-- The part `t ∈ [-3, 3]` of the lower strand of the standard crossing lies in the standard
ball. -/
theorem underArc_mem_standardBall {t : ℝ} (ht : t ∈ Icc (-3 : ℝ) 3) :
    underArc t ∈ Skein.standardBall := by
  rw [Skein.mem_standardBall_iff]
  simp only [underArc, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  refine ⟨by norm_num, abs_le.2 ⟨ht.1, ht.2⟩, abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [Skein.hill_le_one t]
  · linarith [Skein.hill_nonneg t]

/-- The reflection in the plane `z = 0` maps the standard ball to itself. -/
theorem mirrorMap_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Skein.standardBall) : mirrorMap p ∈ Skein.standardBall := by
  rw [Skein.mem_standardBall_iff] at hp ⊢
  simp only [mirrorMap_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, abs_neg]
  exact hp

/-- The reflection in the plane `z = 0` is an involution. -/
theorem mirrorMap_mirrorMap (p : EuclideanSpace ℝ (Fin 3)) : mirrorMap (mirrorMap p) = p := by
  ext k
  fin_cases k <;> simp [mirrorMap_apply]

end Knot
