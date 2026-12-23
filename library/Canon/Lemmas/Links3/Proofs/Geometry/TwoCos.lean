import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.Scales
import Canon.Published3.Geometry.ComparisonAngle

/-!
# Twice the cosine of the comparison angle
-/

namespace Published3.Links.TwoCos

variable {X : Type*} [MetricSpace X]

/-- The quotient of the law of cosines is twice the cosine of the comparison angle. -/
theorem twoCos_eq_two_mul_cos (y p q : X) :
    ConicalScale.twoCos y p q = 2 * Real.cos (comparisonAngle p y q) := by
  have h : (dist p y ^ 2 + dist q y ^ 2 - dist p q ^ 2) / (2 * dist p y * dist q y) =
      ConicalScale.twoCos y p q / 2 := by
    rw [ConicalScale.twoCos, dist_comm p y, dist_comm q y, div_div]
    ring_nf
  have hb : |ConicalScale.twoCos y p q| ≤ 2 := by
    rcases (dist_nonneg (x := y) (y := p)).eq_or_lt with hp | hp
    · simp [ConicalScale.twoCos, ← hp]
    rcases (dist_nonneg (x := y) (y := q)).eq_or_lt with hq | hq
    · simp [ConicalScale.twoCos, ← hq]
    exact abs_le.2 ⟨ConicalScale.neg_two_le_twoCos hp hq, ConicalScale.twoCos_le_two hp hq⟩
  rw [comparisonAngle, h, Real.cos_arccos] <;> linarith [abs_le.1 hb]

end Published3.Links.TwoCos
