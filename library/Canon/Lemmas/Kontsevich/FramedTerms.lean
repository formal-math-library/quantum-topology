import Canon.Kontsevich.Framed
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.Completion

/-!
# The terms of low degree of the framed Kontsevich integral of a knot

The framed integral of a knot with framing number `w`, and its final version, begin with the
diagram without chords, and their term of degree one is `w / 2` times the diagram with one chord.
The inverse of the framed integral of the hump with framing zero begins with the diagram without
chords and has no term of degree one. The same holds for the final framed integral multiplied by
this inverse.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram

/-- The series `exp (z Θ)` begins with the diagram without chords. -/
theorem framedIntegral.expTheta_apply_zero (z : ℂ) :
    (framedIntegral.expTheta z 0 : Space ℂ 1) = 1 := by
  change (z ^ 0 / ((0 : ℕ).factorial : ℂ)) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ 0
    = _
  rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]

/-- The term of degree one of `exp (z Θ)` is `z Θ`. -/
theorem framedIntegral.expTheta_apply_one (z : ℂ) :
    (framedIntegral.expTheta z 1 : Space ℂ 1)
      = z • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) := by
  change (z ^ 1 / ((1 : ℕ).factorial : ℂ)) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ 1
    = _
  rw [pow_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one]

/-- For a knot `K` with framing number `w` the framed integral is `Z(K) · exp (w Θ / 2)`. -/
theorem framedIntegral_eq_mul
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    framedIntegral K w
      = framedIntegral.toFramed (integral K) * framedIntegral.expTheta ((w 0 : ℂ) / 2) := by
  rw [mul_comm]
  rfl

/-- For a knot with framing zero the framed integral is the Kontsevich integral, regarded as a
series of framed chord diagrams. -/
theorem framedIntegral_knot_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    framedIntegral K 0 = framedIntegral.toFramed (integral K) := by
  have hexp : framedIntegral.expTheta 0 = 1 := by
    funext d
    apply Subtype.ext
    change ((0 : ℂ) ^ d / (d.factorial : ℂ)) •
      Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d = _
    rw [Space.Completed.one_apply]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [if_pos rfl, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
    · rw [if_neg hd.ne', zero_pow hd.ne', zero_div, zero_smul]
  rw [framedIntegral_eq_mul, Pi.zero_apply, Int.cast_zero, zero_div, hexp, mul_one]

/-- The framed integral of a knot begins with the diagram without chords. -/
theorem framedIntegral_apply_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) : (framedIntegral K w 0 : Space ℂ 1) = 1 := by
  rw [framedIntegral_eq_mul, Space.Completed.mul_apply_zero]
  change unframedSection ℂ 1 (integral K 0) * _ = _
  rw [integral_knot_apply_zero, unframedSection_one, framedIntegral.expTheta_apply_zero, one_mul]

/-- The term of degree one of the framed integral of a knot with framing number `w` is `w / 2`
times the diagram with one chord. -/
theorem framedIntegral_apply_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    (framedIntegral K w 1 : Space ℂ 1)
      = ((w 0 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) := by
  rw [framedIntegral_eq_mul, Space.Completed.mul_apply_one]
  change unframedSection ℂ 1 (integral K 0) * _ + unframedSection ℂ 1 (integral K 1) * _ = _
  rw [integral_knot_apply_zero, integral_knot_apply_one, unframedSection_one, map_zero,
    framedIntegral.expTheta_apply_zero, framedIntegral.expTheta_apply_one, one_mul, zero_mul,
    add_zero]

/-- The inverse of the framed integral of the hump begins with the diagram without chords. -/
theorem inverse_framedIntegral_hump_apply_zero :
    (Ring.inverse (framedIntegral hump 0) 0 : Space ℂ 1) = 1 :=
  Space.Completed.ringInverse_apply_zero (framedIntegral_apply_zero hump 0)

/-- The inverse of the framed integral of the hump has no term of degree one. -/
theorem inverse_framedIntegral_hump_apply_one :
    (Ring.inverse (framedIntegral hump 0) 1 : Space ℂ 1) = 0 := by
  rw [Space.Completed.ringInverse_apply_one (framedIntegral_apply_zero hump 0),
    framedIntegral_apply_one]
  simp

/-- For a knot the final framed integral is `Z^fr(K) / Z^fr(H) ^ (c / 2)`. -/
theorem finalFramedIntegral_eq_mul
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    finalFramedIntegral K w
      = framedIntegral K w * Ring.inverse (framedIntegral hump 0) ^ (numCritical K 0 / 2) := by
  rw [mul_comm]
  rfl

/-- The final framed integral of a knot begins with the diagram without chords. -/
theorem finalFramedIntegral_apply_zero
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) : (finalFramedIntegral K w 0 : Space ℂ 1) = 1 := by
  rw [finalFramedIntegral_eq_mul, Space.Completed.mul_apply_zero, framedIntegral_apply_zero,
    Space.Completed.pow_apply_zero inverse_framedIntegral_hump_apply_zero, one_mul]

/-- The term of degree one of the final framed integral of a knot with framing number `w` is
`w / 2` times the diagram with one chord. -/
theorem finalFramedIntegral_apply_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    (finalFramedIntegral K w 1 : Space ℂ 1)
      = ((w 0 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) := by
  rw [finalFramedIntegral_eq_mul, Space.Completed.mul_apply_one, framedIntegral_apply_zero,
    framedIntegral_apply_one,
    Space.Completed.pow_apply_zero inverse_framedIntegral_hump_apply_zero,
    Space.Completed.pow_apply_one inverse_framedIntegral_hump_apply_zero,
    inverse_framedIntegral_hump_apply_one, smul_zero, mul_zero, zero_add, mul_one]

/-- The final framed integral of a knot with framing number `w`, multiplied by the inverse of the
framed integral of the hump: its term of degree one is `w / 2` times the diagram with one
chord. -/
theorem finalFramedIntegral_mul_inverse_apply_one
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    ((finalFramedIntegral K w * Ring.inverse (framedIntegral hump 0)) 1 : Space ℂ 1)
      = ((w 0 : ℂ) / 2) • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) := by
  rw [Space.Completed.mul_apply_one, finalFramedIntegral_apply_zero,
    finalFramedIntegral_apply_one, inverse_framedIntegral_hump_apply_zero,
    inverse_framedIntegral_hump_apply_one, mul_zero, zero_add, mul_one]

end Kontsevich

end
