/-
The framed Kontsevich integral of the hump with framing zero.
-/
import Canon.Lemmas.Kontsevich.FramedTerms

/-!
# The framed Kontsevich integral of the hump

The framed integral `Z^fr(H)` of the hump with framing zero begins with the diagram without
chords, has no term of degree one, and its term of degree two is not zero. Hence it is invertible
in the completed algebra of chord diagrams on a circle, and none of its powers with a positive
exponent is the unit: dividing by one power of it or by another gives different results.

## Main results

* `ChordDiagram.Space.Completed.pow_apply_two`: the term of degree two of a power of a series
  that begins with `1` and has no term of degree one.
* `Kontsevich.isUnit_framedIntegral_hump`, `Kontsevich.framedIntegral_hump_pow_ne_one`.
-/

open scoped Manifold

noncomputable section

namespace ChordDiagram

variable {R : Type*} [CommRing R]

/-- The term of degree two of the `n`-th power of a formal sum of chord diagrams on a circle that
begins with the diagram without chords and has no term of degree one is `n` times its term of
degree two. -/
theorem Space.Completed.pow_apply_two {a : Space.Completed R 1} (h0 : (a 0 : Space R 1) = 1)
    (h1 : (a 1 : Space R 1) = 0) (n : ℕ) : ((a ^ n) 2 : Space R 1) = n • (a 2 : Space R 1) := by
  induction n with
  | zero => rw [pow_zero, Space.Completed.one_apply, if_neg two_ne_zero, zero_smul]
  | succ n ih =>
    rw [pow_succ, Space.Completed.mul_apply_two, ih, h0, h1, Space.Completed.pow_apply_zero h0,
      Space.Completed.pow_apply_one h0, h1, smul_zero, mul_zero, add_zero, one_mul, mul_one,
      succ_nsmul, add_comm]

end ChordDiagram

namespace Kontsevich

open ChordDiagram

/-- The framed integral of the hump with framing zero is invertible. -/
theorem isUnit_framedIntegral_hump : IsUnit (framedIntegral hump 0) :=
  Space.Completed.isUnit_of_apply_zero _ (framedIntegral_apply_zero hump 0)

/-- The framed integral of the hump with framing zero has no term of degree one. -/
theorem framedIntegral_hump_apply_one : (framedIntegral hump 0 1 : Space ℂ 1) = 0 := by
  rw [framedIntegral_apply_one]
  simp

/-- The term of degree two of the framed integral of the hump with framing zero is not zero: it
is the lift of the term of degree two of the Kontsevich integral of the hump. -/
theorem framedIntegral_hump_apply_two_ne_zero : (framedIntegral hump 0 2 : Space ℂ 1) ≠ 0 := by
  intro h
  rw [framedIntegral_eq_mul, Space.Completed.mul_apply_two] at h
  have e0 : (framedIntegral.expTheta (((0 : Fin 1 → ℤ) 0 : ℂ) / 2) 0 : Space ℂ 1) = 1 :=
    framedIntegral.expTheta_apply_zero _
  have e1 : (framedIntegral.expTheta (((0 : Fin 1 → ℤ) 0 : ℂ) / 2) 1 : Space ℂ 1) = 0 := by
    rw [framedIntegral.expTheta_apply_one]
    simp
  have e2 : (framedIntegral.expTheta (((0 : Fin 1 → ℤ) 0 : ℂ) / 2) 2 : Space ℂ 1) = 0 := by
    change ((((0 : Fin 1 → ℤ) 0 : ℂ) / 2) ^ 2 / ((Nat.factorial 2 : ℕ) : ℂ)) • _ ^ 2 = 0
    simp
  rw [e0, e1, e2, mul_zero, mul_zero, zero_add, zero_add, mul_one] at h
  have h5 : unframedSection ℂ 1 (integral hump 2) = 0 := h
  have h6 : (integral hump 2 : ReducedSpace ℂ 1) = 0 :=
    unframedSection_injective ℂ (by rw [h5, map_zero])
  exact integral_apply_two_ne_zero_of_eq_hump hump (fun _ => rfl) (fun _ _ => rfl) h6

/-- No power with a positive exponent of the framed integral of the hump with framing zero is the
unit of the completed algebra of chord diagrams. -/
theorem framedIntegral_hump_pow_ne_one {n : ℕ} (hn : n ≠ 0) : framedIntegral hump 0 ^ n ≠ 1 := by
  intro h
  have h2 : ((framedIntegral hump 0 ^ n) 2 : Space ℂ 1) = 0 := by
    rw [h, Space.Completed.one_apply, if_neg two_ne_zero]
  rw [Space.Completed.pow_apply_two (framedIntegral_apply_zero hump 0)
    framedIntegral_hump_apply_one, ← Nat.cast_smul_eq_nsmul ℂ] at h2
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact hn (by exact_mod_cast h3)
  · exact framedIntegral_hump_apply_two_ne_zero h3

end Kontsevich

end
