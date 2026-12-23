/-
The transformation of the sum for a tetrahedron into Racah's sum.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Factorial

/-!
# The transformation into Racah's sum

The composite of three Clebsch–Gordan maps along a triangle is a sum over one index.  Two sums of
Saalschütz turn it into the symmetric sum of Racah, for every sign of the differences.

## Main results

* `FurtherTheory.QuantumSixJ.sum_eq_racah`
-/

open Finset QuantumGroup

namespace FurtherTheory.QuantumSixJ

variable {K : Type*} [Field K] {v : Kˣ} (hv : ∀ n : ℕ, n ≠ 0 → qInt v n ≠ 0)

include hv

/-- The inner sum of the transformation. -/
theorem sum_inner {ab cd ce de fa bd df : ℕ} (h₃ : fa + bd = ab + cd) (h₄ : fa + de = ab + df)
    (k : ℕ) :
    ∑ x ∈ range (bd + 1), (-1) ^ x * (fac v (ce + ab + x - k) * fac v (bd + df - x) *
        (ifac v (x - k) * ifac v (bd - x) * ifac v (de - x) * ifac v (ce + fa + 1 + x))) =
      (-1) ^ k * (fac v (ce + ab) * fac v cd * fac v df * fac v (ce + fa + 1 + bd + de - k) *
        (ifac v (ce + fa + 1 + bd) * ifac v (ce + fa + 1 + de) * ifac v (bd - k) *
          ifac v (de - k) * ifac v (fa - ab + k))) := by
  by_cases hk : k ≤ bd ∧ k ≤ de
  · obtain ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩ := And.imp Nat.exists_eq_add_of_le Nat.exists_eq_add_of_le hk
    rw [← sum_range_add_sum_Ico _ (show k ≤ k + m + 1 by omega), sum_eq_zero, zero_add,
      sum_Ico_eq_sum_range, show k + m + 1 - k = m + 1 by omega]
    · have h := sum_fac_two hv (g := fa - ab + k) (w := ce + fa + 1 + k) (m := m) (n := n)
        (w' := ce + ab) (by omega) (by omega) (by push_cast; ring)
      rw [show (fa : ℤ) - ab + k + m = cd by omega, show (fa : ℤ) - ab + k + n = df by omega,
        show (ce : ℤ) + fa + 1 + k + m + n = ce + fa + 1 + ((k + m : ℕ) : ℤ) + ((k + n : ℕ) : ℤ) - k
          by push_cast; ring,
        show (ce : ℤ) + fa + 1 + k + m = ce + fa + 1 + ((k + m : ℕ) : ℤ) by push_cast; ring,
        show (ce : ℤ) + fa + 1 + k + n = ce + fa + 1 + ((k + n : ℕ) : ℤ) by push_cast; ring] at h
      rw [show ((k + m : ℕ) : ℤ) - k = m by push_cast; ring,
        show ((k + n : ℕ) : ℤ) - k = n by push_cast; ring]
      have e : ∀ i ∈ range (m + 1), (-1 : K) ^ (k + i) * (fac v (ce + ab + ((k + i : ℕ) : ℤ) - k) *
          fac v (((k + m : ℕ) : ℤ) + df - ((k + i : ℕ) : ℤ)) * (ifac v (((k + i : ℕ) : ℤ) - k) *
            ifac v (((k + m : ℕ) : ℤ) - ((k + i : ℕ) : ℤ)) *
              ifac v (((k + n : ℕ) : ℤ) - ((k + i : ℕ) : ℤ)) *
                ifac v (ce + fa + 1 + ((k + i : ℕ) : ℤ)))) =
          (-1) ^ k * ((-1) ^ i * (fac v (((ce + ab : ℕ) : ℤ) + i) *
            fac v (m + n + (fa - ab + k) - i) * (ifac v i * ifac v (m - i) * ifac v (n - i) *
              ifac v (ce + fa + 1 + k + i)))) := by
        intro i _
        rw [show (ce : ℤ) + ab + ((k + i : ℕ) : ℤ) - k = ((ce + ab : ℕ) : ℤ) + i by push_cast; ring,
          show ((k + m : ℕ) : ℤ) + df - ((k + i : ℕ) : ℤ) = m + n + (fa - ab + k) - i by
            push_cast; omega, show ((k + i : ℕ) : ℤ) - k = i by push_cast; ring,
          show ((k + m : ℕ) : ℤ) - ((k + i : ℕ) : ℤ) = m - i by push_cast; ring,
          show ((k + n : ℕ) : ℤ) - ((k + i : ℕ) : ℤ) = n - i by push_cast; ring,
          show (ce : ℤ) + fa + 1 + ((k + i : ℕ) : ℤ) = ce + fa + 1 + k + i by push_cast; ring,
          pow_add]
        ring
      rw [sum_congr rfl e, ← mul_sum, h, Nat.cast_add ce ab]
      ring
    · intro x hx
      rw [ifac_of_neg v (show (x : ℤ) - k < 0 by have := mem_range.1 hx; omega)]
      ring
  · rw [sum_eq_zero]
    · rcases not_and_or.1 hk with h | h
      · rw [ifac_of_neg v (show (bd : ℤ) - k < 0 by omega)]; ring
      · rw [ifac_of_neg v (show (de : ℤ) - k < 0 by omega)]; ring
    · intro x hx
      have := mem_range.1 hx
      by_cases h : x < k
      · rw [ifac_of_neg v (show (x : ℤ) - k < 0 by omega)]; ring
      · rw [ifac_of_neg v (show (de : ℤ) - x < 0 by omega)]; ring

/-- **The transformation into Racah's sum.** -/
theorem sum_eq_racah {ab cd ce de ea ef fa bf bd df : ℕ} (h₁ : ef + ea = ce + de)
    (h₂ : ef + ab = bf + de) (h₃ : fa + bd = ab + cd) (h₄ : fa + de = ab + df) :
    ∑ x ∈ range (bd + 1), (-1) ^ x * (fac v (bf + x) * fac v (ce + x) * fac v (bd + df - x) *
        (ifac v x * ifac v (bd - x) * ifac v (de - x) * ifac v (ef - de + x) *
          ifac v (ce + fa + 1 + x))) =
      fac v ea * fac v ab * fac v ce * fac v bf * fac v cd * fac v df *
        (ifac v (ce + fa + 1 + bd) * ifac v (ce + fa + 1 + de)) *
          ∑ k ∈ range (ea + 1), (-1) ^ k * (fac v (ce + fa + 1 + bd + de - k) *
            (ifac v k * ifac v (ef - de + k) * ifac v (ea - k) * ifac v (ab - k) *
              ifac v (bd - k) * ifac v (de - k) * ifac v (fa - ab + k))) := by
  have e1 := fac_mul_ifac hv (Int.natCast_nonneg ea)
  have e2 := fac_mul_ifac hv (Int.natCast_nonneg ab)
  have e3 := fac_mul_ifac hv (Int.natCast_nonneg ce)
  have e4 := fac_mul_ifac hv (Int.natCast_nonneg bf)
  have e5 := fac_mul_ifac hv (show (0 : ℤ) ≤ ce + ab by omega)
  have hx : ∀ x ∈ range (bd + 1), (-1 : K) ^ x * (fac v (bf + x) * fac v (ce + x) *
      fac v (bd + df - x) * (ifac v x * ifac v (bd - x) * ifac v (de - x) * ifac v (ef - de + x) *
        ifac v (ce + fa + 1 + x))) =
      ∑ k ∈ range (ea + 1), fac v ea * fac v ab * fac v ce * fac v bf * ifac v (ce + ab) *
        (ifac v k * ifac v (ef - de + k) * ifac v (ea - k) * ifac v (ab - k)) *
          ((-1) ^ x * (fac v (ce + ab + x - k) * fac v (bd + df - x) * (ifac v (x - k) *
            ifac v (bd - x) * ifac v (de - x) * ifac v (ce + fa + 1 + x)))) := by
    intro x _
    have h := sum_fac_three hv (p := ef - de) (m := ea) (n := ab) (by omega) (by omega) x
    rw [show (ef : ℤ) - de + ea = ce by omega, show (ef : ℤ) - de + ab = bf by omega] at h
    have e : ∀ k ∈ range (ea + 1), fac v ea * fac v ab * fac v ce * fac v bf * ifac v (ce + ab) *
        (ifac v k * ifac v (ef - de + k) * ifac v (ea - k) * ifac v (ab - k)) *
          ((-1) ^ x * (fac v (ce + ab + x - k) * fac v (bd + df - x) * (ifac v (x - k) *
            ifac v (bd - x) * ifac v (de - x) * ifac v (ce + fa + 1 + x)))) =
        fac v ea * fac v ab * fac v ce * fac v bf * ifac v (ce + ab) * (-1) ^ x *
          fac v (bd + df - x) * (ifac v (bd - x) * ifac v (de - x) * ifac v (ce + fa + 1 + x)) *
          (fac v (ce + ab + x - k) * (ifac v k * ifac v (ef - de + k) * ifac v (ea - k) *
            ifac v (ab - k) * ifac v (x - k))) := fun k _ => by ring
    rw [sum_congr rfl e, ← mul_sum, h]
    calc
      _ = (fac v ea * ifac v ea) * (fac v ab * ifac v ab) * (fac v ce * ifac v ce) *
          (fac v bf * ifac v bf) * (fac v (ce + ab) * ifac v (ce + ab)) *
          ((-1 : K) ^ x * (fac v (bf + x) * fac v (ce + x) * fac v (bd + df - x) *
            (ifac v x * ifac v (bd - x) * ifac v (de - x) * ifac v (ef - de + x) *
              ifac v (ce + fa + 1 + x)))) := by
        rw [e1, e2, e3, e4, e5]; ring
      _ = _ := by ring
  rw [sum_congr rfl hx, sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, sum_inner hv h₃ h₄]
  linear_combination (fac v ea * fac v ab * fac v ce * fac v bf * (ifac v k * ifac v (ef - de + k) *
    ifac v (ea - k) * ifac v (ab - k)) * ((-1) ^ k * (fac v cd * fac v df *
      fac v (ce + fa + 1 + bd + de - k) * (ifac v (ce + fa + 1 + bd) * ifac v (ce + fa + 1 + de) *
        ifac v (bd - k) * ifac v (de - k) * ifac v (fa - ab + k))))) * e5

end FurtherTheory.QuantumSixJ
