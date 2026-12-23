/-
Racah's sum in the numbers of strands of a tetrahedron.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Tetrahedron
import Canon.RepresentationTheory.QuantumGroup.SixJ.Symbol

/-!
# Racah's sum in the numbers of strands

The bare quantum 6j-symbol of six colours is, up to a sign, the sum that gives the value of the
tetrahedral graph of Weyl modules.

## Main results

* `FurtherTheory.QuantumSixJ.sixJSymbol_eq`
* `FurtherTheory.QuantumSixJ.sixJSymbol_symm`: a symmetry of the symbol.
-/

open QuantumGroup Finset

namespace FurtherTheory.QuantumSixJ

/-- **Racah's sum in the numbers of strands.** -/
theorem sixJSymbol_eq (v : ℂˣ) {a b c d e f : ℕ}
    {ab ac bc cd ce de ea ef fa bd bf df : ℕ} (ha : ab + ac = a) (hb : ab + bc = b)
    (hc : bc + ac = c) (hc' : cd + ce = c) (hd : cd + de = d) (he : de + ce = e) (he' : ef + ea = e)
    (hf : ef + fa = f) (ha' : fa + ea = a) (hf' : df + bf = f) (hd' : df + bd = d)
    (hb' : bd + bf = b) :
    sixJSymbol v a b c d e f = (-1) ^ (ce + fa + bd + de) * strandSum v ab ce de ea ef fa bd := by
  have t0 : (a + b + c) / 2 = ab + bc + ac := by omega
  have t1 : (a + e + f) / 2 = ea + ef + fa := by omega
  have t2 : (b + d + f) / 2 = bd + bf + df := by omega
  have t3 : (c + d + e) / 2 = cd + ce + de := by omega
  have q0 : (a + b + d + e) / 2 = ce + fa + bd + de := by omega
  have q1 : (a + c + d + f) / 2 = ce + fa + cd + de := by omega
  have q2 : (b + c + e + f) / 2 = ce + fa + bd + ef := by omega
  rw [sixJSymbol, racahSum]
  simp only [racahFaceSum, racahQuadSum, Matrix.cons_val, t0, t1, t2, t3, q0, q1, q2]
  have hb1 (n : ℕ) : balancedFactorial v n = fac v (n : ℤ) := rfl
  have hb2 (n m : ℕ) (hm : m ≤ n) : balancedFactorial v (n - m) = fac v ((n : ℤ) - m) := by
    rw [hb1, Nat.cast_sub hm]
  have hi (z : ℤ) (hz : 0 ≤ z) : (fac v z)⁻¹ = ifac v z := by
    rw [ifac, if_pos hz]; rfl
  let G : ℕ → ℂ := fun z => (-1) ^ z * (fac v ((z : ℤ) + 1) *
    (ifac v ((z : ℤ) - (ab + bc + ac : ℕ)) * ifac v ((z : ℤ) - (ea + ef + fa : ℕ)) *
      ifac v ((z : ℤ) - (bd + bf + df : ℕ)) * ifac v ((z : ℤ) - (cd + ce + de : ℕ)) *
      (ifac v ((ce + fa + bd + de : ℕ) - (z : ℤ)) * ifac v ((ce + fa + cd + de : ℕ) - (z : ℤ)) *
        ifac v ((ce + fa + bd + ef : ℕ) - (z : ℤ)))))
  have hsub : ∑ z ∈ Icc
      (max (max (ab + bc + ac) (ea + ef + fa)) (max (bd + bf + df) (cd + ce + de)))
      (min (ce + fa + bd + de) (min (ce + fa + cd + de) (ce + fa + bd + ef))), G z =
      ∑ z ∈ range (ce + fa + bd + de + 1), G z := by
    refine sum_subset (fun z hz => ?_) fun z _ hz => ?_
    · simp only [mem_Icc, le_min_iff] at hz
      exact mem_range.2 (by omega)
    · simp only [mem_Icc, max_le_iff, le_min_iff, not_and_or, not_le] at hz
      simp only [G]
      rcases hz with ((hz | hz) | hz | hz) | hz | hz | hz
      · rw [ifac_of_neg v (show (z : ℤ) - (ab + bc + ac : ℕ) < 0 by omega)]; ring
      · rw [ifac_of_neg v (show (z : ℤ) - (ea + ef + fa : ℕ) < 0 by omega)]; ring
      · rw [ifac_of_neg v (show (z : ℤ) - (bd + bf + df : ℕ) < 0 by omega)]; ring
      · rw [ifac_of_neg v (show (z : ℤ) - (cd + ce + de : ℕ) < 0 by omega)]; ring
      · rw [ifac_of_neg v (show ((ce + fa + bd + de : ℕ) : ℤ) - z < 0 by omega)]; ring
      · rw [ifac_of_neg v (show ((ce + fa + cd + de : ℕ) : ℤ) - z < 0 by omega)]; ring
      · rw [ifac_of_neg v (show ((ce + fa + bd + ef : ℕ) : ℤ) - z < 0 by omega)]; ring
  refine Eq.trans (sum_congr rfl fun z hz => ?_) (hsub.trans ?_)
  · simp only [mem_Icc, max_le_iff, le_min_iff] at hz
    obtain ⟨⟨⟨z0, z1⟩, z2, z3⟩, z4, z5, z6⟩ := hz
    rw [Fin.prod_univ_four, Fin.prod_univ_three]
    simp only [Matrix.cons_val, G]
    rw [hb2 _ _ z0, hb2 _ _ z1, hb2 _ _ z2, hb2 _ _ z3, hb2 _ _ z4, hb2 _ _ z5, hb2 _ _ z6,
      hb1, div_eq_mul_inv]
    simp only [mul_inv]
    rw [hi _ (sub_nonneg.2 (Nat.cast_le.2 z0)), hi _ (sub_nonneg.2 (Nat.cast_le.2 z1)),
      hi _ (sub_nonneg.2 (Nat.cast_le.2 z2)), hi _ (sub_nonneg.2 (Nat.cast_le.2 z3)),
      hi _ (sub_nonneg.2 (Nat.cast_le.2 z4)), hi _ (sub_nonneg.2 (Nat.cast_le.2 z5)),
      hi _ (sub_nonneg.2 (Nat.cast_le.2 z6)), Nat.cast_succ]
    ring
  · rw [← sum_range_reflect, strandSum, mul_sum,
      ← sum_subset (range_subset_range.2 (show ea + 1 ≤ ce + fa + bd + de + 1 by omega))]
    · refine sum_congr rfl fun i hi' => ?_
      obtain ⟨m, hm⟩ : ∃ m, ce + fa + bd + de = i + m := ⟨ce + fa + bd + de - i, by
        have := mem_range.1 hi'; omega⟩
      have e1 : ((-1 : ℂ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
      simp only [G]
      rw [show ce + fa + bd + de + 1 - 1 - i = m by omega, show (m : ℤ) + 1 =
        ce + fa + 1 + bd + de - i by omega, show (m : ℤ) - (ab + bc + ac : ℕ) = de - i by omega,
        show (m : ℤ) - (ea + ef + fa : ℕ) = bd - i by omega,
        show (m : ℤ) - (bd + bf + df : ℕ) = ea - i by omega,
        show (m : ℤ) - (cd + ce + de : ℕ) = ab - i by omega,
        show ((ce + fa + bd + de : ℕ) : ℤ) - m = i by omega,
        show ((ce + fa + cd + de : ℕ) : ℤ) - m = fa - ab + i by omega,
        show ((ce + fa + bd + ef : ℕ) : ℤ) - m = ef - de + i by omega, hm, pow_add]
      linear_combination -((-1) ^ m * (fac v (ce + fa + 1 + bd + de - i) * (ifac v i *
        ifac v (ef - de + i) * ifac v (ea - i) * ifac v (ab - i) * ifac v (bd - i) *
          ifac v (de - i) * ifac v (fa - ab + i)))) * e1
    · intro i hi₁ hi₂
      have h₁ := mem_range.1 hi₁
      have h₂ := mt mem_range.2 hi₂
      simp only [G]
      rw [ifac_of_neg v (show ((ce + fa + bd + de + 1 - 1 - i : ℕ) : ℤ) - (bd + bf + df : ℕ) < 0 by
        omega)]
      ring

/-- A symmetry of the symbol. -/
theorem sixJSymbol_symm (v : ℂˣ) (a b c d e f : ℕ) :
    sixJSymbol v a f e d c b = sixJSymbol v a b c d e f := by
  have t0 : a + f + e = a + e + f := by omega
  have t1 : a + c + b = a + b + c := by omega
  have t2 : f + d + b = b + d + f := by omega
  have t3 : e + d + c = c + d + e := by omega
  have q0 : a + f + d + c = a + c + d + f := by omega
  have q1 : a + e + d + b = a + b + d + e := by omega
  have q2 : f + e + c + b = b + c + e + f := by omega
  simp only [sixJSymbol, racahSum, racahFaceSum, racahQuadSum, Fin.prod_univ_four,
    Fin.prod_univ_three, Matrix.cons_val, t0, t1, t2, t3, q0, q1, q2]
  rw [max_comm ((a + e + f) / 2), min_left_comm]
  refine sum_congr rfl fun z _ => ?_
  congr 1
  ring

end FurtherTheory.QuantumSixJ
