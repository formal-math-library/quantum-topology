/-
The orthonormal frame of su(2) and its standard generators.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.SuTwoFrame
import Canon.SU2Rep.TraceForm

/-!
# The orthonormal frame of `su(2)`

The matrices `Gauge.suTwoFrame`, orthonormal for `-tr (X Y)`, are the standard generators
`T₃`, `T₂`, `T₁` of `su(2)` (`SU2Rep.standardGenerator`), each multiplied by `-√2`.
-/

noncomputable section

namespace Published2.Links.Gauge

/-- **The orthonormal frame of `su(2)`** consists of the standard generators, in the opposite order
and multiplied by `-√2`. -/
theorem suTwoFrame_eq (j : Fin 3) :
    Gauge.suTwoFrame j =
      (-√2 : ℝ) • (SU2Rep.standardGenerator j.rev : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := fun h' ↦ by simp [h'] at h
  have hi : Gauge.invSqrtTwo = (√2 : ℝ) / 2 := by
    rw [Gauge.invSqrtTwo, Complex.ofReal_inv, ← h]
    field_simp
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [Gauge.suTwoFrame, SU2Rep.standardGenerator, SU2Rep.pauliMatrix, hi] <;> ring_nf <;>
    simp <;> ring

end Published2.Links.Gauge
