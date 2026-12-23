/-
The composite of three maps between modules `V_n` round a triangle.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Graph
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Table
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Transformation

/-!
# The sum round a triangle

A corner entry of the composite of three maps round a triangle is a double sum of quantum
factorials.  Vandermonde's sum removes one of the two indices.

## Main results

* `FurtherTheory.QuantumSixJ.sum_triangle`
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumSl2 QuantumSl2.WeightModuleB Finset

universe u

namespace FurtherTheory.QuantumSixJ

variable {k : Type u} [Field k] {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → qInt q n ≠ 0)

include hq

/-- The entry at the highest weight of the source and of the first factor. -/
theorem IsTable.top {p : ℤ → ℤ → ℤ → k} {r s t : ℕ} (h : IsTable q (r + s) (s + t) (r + t) p) :
    p 0 s 0 = ((q ^ ((t : ℤ) * (r + s) - r * (s + t)) : kˣ) : k) *
      (fac q (r + s) * fac q t * (ifac q s * ifac q (r + t))) * p r (s + t) (r + t) := by
  have h1 := h.second hq le_rfl
  have h2 := h.first le_rfl
  have e1 := fac_mul_ifac hq (Int.natCast_nonneg r)
  have e4 := fac_mul_ifac hq (show (0 : ℤ) ≤ 0 by omega)
  have h5 : fac q (0 : ℤ) = 1 := qFactorial_zero q
  rw [h5, one_mul] at e4
  rw [sub_self, show (r : ℤ) + t - r = t by ring, h2, e4] at h1
  have e2 := val_zpow_mul_neg q ((t : ℤ) * (r + s))
  have e3 := val_zpow_add q ((t : ℤ) * (r + s)) (-(r * (s + t)))
  rw [← sub_eq_add_neg] at e3
  rw [e3, show (r : ℤ) + s = s + r by ring]
  rw [show (r : ℤ) + s = s + r by ring] at e2 h1
  linear_combination ((q ^ ((t : ℤ) * (s + r)) : kˣ) : k) * h1 - p 0 s 0 * e2 +
    ((q ^ ((t : ℤ) * (s + r)) : kˣ) : k) * ((q ^ (-(r * (s + t)) : ℤ) : kˣ) : k) * fac q (s + r) *
      fac q t * ifac q s * ifac q (r + t) * p r (s + t) (r + t) * e1

section Sum

variable {P R T : ℤ → ℤ → ℤ → k} {ab cd ce de ea ef fa bd bf df : ℕ}

/-- One term of the sum round a triangle. -/
theorem triangle_term (hP : IsTable q (cd + de) (de + ce) (cd + ce) P)
    (hR : IsTable q (ef + fa) (fa + ea) (ef + ea) R)
    (hT : IsTable q (df + bd) (bd + bf) (df + bf) T)
    (h₁ : ef + ea = de + ce) (h₂ : df + bf = ef + fa) (h₃ : df + bd = cd + de)
    (h₄ : ef + ab = bf + de) {i : ℕ} (hi : i ≤ de) :
    (-1) ^ i * ((q ^ (((cd : ℤ) + i) * (cd + i - 1) - (cd + de) * (cd + i)) : kˣ) : k) *
        (T (de - i) (bd + ef - de) (ef - i) * R (ef - i) (fa + ea) (ef + ea - i) *
          P (cd + i) (de + ce - i) (cd + ce)) =
      ∑ m ∈ range (bd + 1), (-1) ^ m * ((q ^ ((cd : ℤ) * (cd - 1) - (cd + de) * cd -
          (ef - de + m) * cd + (ef - de + m) * m - m * (bf - bd) - m * (m + 1)) : kˣ) : k) *
        (fac q ef * ifac q fa * ifac q (ef + ea) * fac q bd * fac q (bf + m) * fac q (df + bd - m) *
          (ifac q (bd - m) * ifac q bf * ifac q (df + bd) * ifac q m) * ifac q (ef - de + m) *
          T 0 bd 0 * R ef (fa + ea) (ef + ea) * P cd (de + ce) (cd + ce)) *
        (((q ^ (-((i : ℤ) * ((ef + ea : ℕ) + fa + 2 - (de - m)))) : kˣ) : k) *
          (fac q (fa + i) * fac q ((ef + ea : ℕ) - i) * (ifac q i * ifac q (de - m - i)))) := by
  by_cases h : i ≤ ef
  · have hl : ((ef - i : ℕ) : ℤ) = ef - i := by omega
    have h1 := hT.general hq (i := de - i) (j := bd + ef - de) (l := ef - i) (by omega) (by omega)
      (by omega) (by omega)
    rw [hl] at h1
    rw [h1, hR.second hq h, hP.lowest hi, sum_mul, sum_mul, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [hT.highest hq (show m ≤ bd by have := mem_range.1 hm; omega)]
    have e1 := fac_mul_ifac hq (show (0 : ℤ) ≤ ef - i by omega)
    have e2 : ((-1 : k) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    have e3 : ((q ^ (((cd : ℤ) + i) * (cd + i - 1) - (cd + de) * (cd + i)) : kˣ) : k) *
        ((q ^ (-((m : ℤ) * (bf - bd)) - m * (m + 1)) : kˣ) : k) *
        ((q ^ (((ef : ℤ) - i - (de - i) + m) * (de - i + m - (df + bd))) : kˣ) : k) *
        ((q ^ (-((i : ℤ) * (fa + ea))) : kˣ) : k) *
        ((q ^ ((i : ℤ) * (de - cd) - i * (i + 1)) : kˣ) : k) =
        ((q ^ ((cd : ℤ) * (cd - 1) - (cd + de) * cd - (ef - de + m) * cd + (ef - de + m) * m -
          m * (bf - bd) - m * (m + 1)) : kˣ) : k) *
        ((q ^ (-((i : ℤ) * ((ef + ea : ℕ) + fa + 2 - (de - m)))) : kˣ) : k) := by
      simp only [← val_zpow_add]
      rw [show (df : ℤ) + bd = cd + de by omega]
      congr 2
      push_cast
      ring
    rw [Nat.cast_add ef ea] at e3 ⊢
    rw [show (ef : ℤ) - i - (de - i) + m = ef - de + m by ring] at e3 ⊢
    rw [show (de : ℤ) - i - m = de - m - i by ring]
    calc
      _ = ((-1) ^ i * (-1) ^ i) * (fac q (ef - i) * ifac q (ef - i)) *
          (((q ^ (((cd : ℤ) + i) * (cd + i - 1) - (cd + de) * (cd + i)) : kˣ) : k) *
            ((q ^ (-((m : ℤ) * (bf - bd)) - m * (m + 1)) : kˣ) : k) *
            ((q ^ (((ef : ℤ) - de + m) * (de - i + m - (df + bd))) : kˣ) : k) *
            ((q ^ (-((i : ℤ) * (fa + ea))) : kˣ) : k) *
            ((q ^ ((i : ℤ) * (de - cd) - i * (i + 1)) : kˣ) : k)) *
          ((-1) ^ m * (fac q ef * ifac q fa * ifac q (ef + ea) * fac q bd * fac q (bf + m) *
            fac q (df + bd - m) * (ifac q (bd - m) * ifac q bf * ifac q (df + bd) * ifac q m) *
            ifac q (ef - de + m) * T 0 bd 0 * R ef (fa + ea) (ef + ea) * P cd (de + ce) (cd + ce)) *
            (fac q (fa + i) * fac q (ef + ea - i) * (ifac q i * ifac q (de - m - i)))) := by ring
      _ = _ := by rw [e1, e2, e3]; ring
  · rw [hR.supp _ _ _ (by omega), sum_eq_zero]
    · ring
    · intro m hm
      by_cases h' : (m : ℤ) ≤ de - i
      · rw [ifac_of_neg q (show (ef : ℤ) - de + m < 0 by omega)]; ring
      · rw [ifac_of_neg q (show (de : ℤ) - m - i < 0 by omega)]; ring

/-- **The sum round a triangle** at its corner. -/
theorem sum_triangle (hP : IsTable q (cd + de) (de + ce) (cd + ce) P)
    (hR : IsTable q (ef + fa) (fa + ea) (ef + ea) R)
    (hT : IsTable q (df + bd) (bd + bf) (df + bf) T)
    (h₁ : ef + ea = de + ce) (h₂ : df + bf = ef + fa) (h₃ : df + bd = cd + de)
    (h₄ : ef + ab = bf + de) :
    ∑ i ∈ range (de + 1), (-1) ^ i * ((q ^ (((cd : ℤ) + i) * (cd + i - 1) - (cd + de) * (cd + i)) :
        kˣ) : k) * (T (de - i) (bd + ef - de) (ef - i) * R (ef - i) (fa + ea) (ef + ea - i) *
          P (cd + i) (de + ce - i) (cd + ce)) =
      ((q ^ (-((cd : ℤ) + de) - cd * ef - de * fa + bd * (bf - df)) : kˣ) : k) *
        (fac q ef * fac q (ef + ea + fa + 1) * (ifac q (ef + ea) * ifac q (df + bf))) *
        (∑ x ∈ range (bd + 1), (-1) ^ x * (fac q (bf + x) * fac q (ce + x) * fac q (bd + df - x) *
          (ifac q x * ifac q (bd - x) * ifac q (de - x) * ifac q (ef - de + x) *
            ifac q (ce + fa + 1 + x)))) *
        (P cd (de + ce) (cd + ce) * R ef (fa + ea) (ef + ea) * T df (bd + bf) (df + bf)) := by
  rw [sum_congr rfl fun i hi => triangle_term hq hP hR hT h₁ h₂ h₃ h₄ (by
    have := mem_range.1 hi; omega : i ≤ de), sum_comm, mul_sum, sum_mul]
  refine sum_congr rfl fun m hm => ?_
  rw [← mul_sum, sum_fac_one hq (e := ef + ea) (b := fa) (m := de) (n := de - m)
    (by push_cast; omega) (by omega), hT.top hq]
  have e1 := fac_mul_ifac hq (Int.natCast_nonneg fa)
  have e2 := fac_mul_ifac hq (Int.natCast_nonneg bd)
  have e3 := fac_mul_ifac hq (Int.natCast_nonneg bf)
  have e4 := fac_mul_ifac hq (show (0 : ℤ) ≤ df + bd by omega)
  have e5 : ((q ^ ((cd : ℤ) * (cd - 1) - (cd + de) * cd - (ef - de + m) * cd + (ef - de + m) * m -
      m * (bf - bd) - m * (m + 1)) : kˣ) : k) *
      ((q ^ ((bf : ℤ) * (df + bd) - df * (bd + bf)) : kˣ) : k) *
      ((q ^ (-((de - m : ℤ) * (fa + 1))) : kˣ) : k) =
      ((q ^ (-((cd : ℤ) + de) - cd * ef - de * fa + bd * (bf - df)) : kˣ) : k) := by
    simp only [← val_zpow_add]
    rw [show (fa : ℤ) = df + bf - ef by omega, show (bd : ℤ) = cd + de - df by omega]
    congr 2
    ring
  rw [show ((ef + ea : ℕ) : ℤ) - (de - m) = ce + m by omega,
    show ((ef + ea : ℕ) : ℤ) + fa + 1 - (de - m) = ce + fa + 1 + m by omega,
    Nat.cast_add ef ea, show (bd : ℤ) + df - m = df + bd - m by ring, ← e5]
  calc
    _ = (fac q fa * ifac q fa) * (fac q bd * ifac q bd) * (fac q bf * ifac q bf) *
        (fac q (df + bd) * ifac q (df + bd)) *
        (((q ^ ((cd : ℤ) * (cd - 1) - (cd + de) * cd - (ef - de + m) * cd + (ef - de + m) * m -
          m * (bf - bd) - m * (m + 1)) : kˣ) : k) *
        ((q ^ ((bf : ℤ) * (df + bd) - df * (bd + bf)) : kˣ) : k) *
        ((q ^ (-((de - m : ℤ) * (fa + 1))) : kˣ) : k) * (-1) ^ m *
        (fac q ef * fac q (ef + ea + fa + 1) * (ifac q (ef + ea) * ifac q (df + bf))) *
        (fac q (bf + m) * fac q (ce + m) * fac q (df + bd - m) *
          (ifac q m * ifac q (bd - m) * ifac q (de - m) * ifac q (ef - de + m) *
            ifac q (ce + fa + 1 + m))) *
        (P cd (de + ce) (cd + ce) * R ef (fa + ea) (ef + ea) * T df (bd + bf) (df + bf))) := by
      ring
    _ = _ := by rw [e1, e2, e3, e4]; ring

end Sum

end FurtherTheory.QuantumSixJ
