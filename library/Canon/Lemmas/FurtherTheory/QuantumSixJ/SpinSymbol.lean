/-
The quantum 6j-symbol of half-integer colours as the value of a tetrahedral graph.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Product
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Vectors

/-!
# The 6j-symbol of half-integer colours

The tetrahedral graphs of modules `V_n` of quantum `sl₂` with four vectors and with four vectors of
the opposite nodes multiply to the square of the quantum 6j-symbol of half-integer colours, up to a
sign and the pairings of the vectors.

## Main results

* `FurtherTheory.QuantumSixJ.normalisedSixJ_mul_eq_spinSixJSymbol_sq`
-/

open QuantumGroup QuantumSl2 TensorCat

namespace FurtherTheory.QuantumSixJ

/-- The square of a triangle coefficient. -/
theorem spinTriangleCoefficient_sq (v : ℂˣ) {a b c ab bc ac : ℕ} (ha : ab + ac = a)
    (hb : ab + bc = b) (hc : bc + ac = c) :
    spinTriangleCoefficient v (a / 2) (b / 2) (c / 2) ^ 2 = strandSq v ab bc ac := by
  have h0 : ⌊(a / 2 + b / 2 - c / 2 : ℚ)⌋₊ = ab := by
    rw [show (a / 2 + b / 2 - c / 2 : ℚ) = (ab : ℕ) by rw [← ha, ← hb, ← hc]; push_cast; ring,
      Nat.floor_natCast]
  have h1 : ⌊(a / 2 + c / 2 - b / 2 : ℚ)⌋₊ = ac := by
    rw [show (a / 2 + c / 2 - b / 2 : ℚ) = (ac : ℕ) by rw [← ha, ← hb, ← hc]; push_cast; ring,
      Nat.floor_natCast]
  have h2 : ⌊(b / 2 + c / 2 - a / 2 : ℚ)⌋₊ = bc := by
    rw [show (b / 2 + c / 2 - a / 2 : ℚ) = (bc : ℕ) by rw [← ha, ← hb, ← hc]; push_cast; ring,
      Nat.floor_natCast]
  have h3 : ⌊(a / 2 + b / 2 + c / 2 : ℚ)⌋₊ = ab + bc + ac := by
    rw [show (a / 2 + b / 2 + c / 2 : ℚ) = (ab + bc + ac : ℕ) by
      rw [← ha, ← hb, ← hc]; push_cast; ring, Nat.floor_natCast]
  rw [spinTriangleCoefficient, h0, h1, h2, h3]
  have h4 := Complex.cpow_nat_inv_pow (balancedFactorial v ab * balancedFactorial v ac *
    balancedFactorial v bc / balancedFactorial v (ab + bc + ac + 1)) two_ne_zero
  rw [one_div]
  refine h4.trans ?_
  have h5 : ifac v ((ab : ℤ) + bc + ac + 1) = (balancedFactorial v (ab + bc + ac + 1))⁻¹ := by
    exact_mod_cast ifac_natCast v (ab + bc + ac + 1)
  rw [strandSq, h5, div_eq_mul_inv]
  change fac v ab * fac v ac * fac v bc * _ = _
  ring

/-- The square of a triangle coefficient does not depend on the order. -/
theorem strandSq_rotate (v : ℂˣ) (i j l : ℕ) : strandSq v i j l = strandSq v l i j := by
  rw [strandSq, strandSq, show (l : ℤ) + i + j + 1 = i + j + l + 1 by ring]
  ring

/-- The square of the symbol of half-integer colours. -/
theorem spinSixJSymbol_sq (v : ℂˣ) {a b c d e f : ℕ}
    {ab ac bc cd ce de ea ef fa bd bf df : ℕ} (ha : ab + ac = a) (hb : ab + bc = b)
    (hc : bc + ac = c) (hc' : cd + ce = c) (hd : cd + de = d) (he : de + ce = e) (he' : ef + ea = e)
    (hf : ef + fa = f) (ha' : fa + ea = a) (hf' : df + bf = f) (hd' : df + bd = d)
    (hb' : bd + bf = b) :
    spinSixJSymbol v (a / 2) (b / 2) (c / 2) (d / 2) (e / 2) (f / 2) ^ 2 =
      (-1) ^ (a + b + c + d + e + f) * (sixJSymbol v a b c d e f ^ 2 * (strandSq v ab bc ac *
        strandSq v cd de ce * strandSq v ef fa ea * strandSq v df bd bf)) := by
  have hf2 (n : ℕ) : ⌊(2 * (n / 2) : ℚ)⌋₊ = n := by
    rw [mul_div_cancel₀ _ (two_ne_zero), Nat.floor_natCast]
  have hs : ⌊(2 * (a / 2 + b / 2 + c / 2 + d / 2 + e / 2 + f / 2) : ℚ)⌋ =
      ((a + b + c + d + e + f : ℕ) : ℤ) := by
    rw [show (2 * (a / 2 + b / 2 + c / 2 + d / 2 + e / 2 + f / 2) : ℚ) =
      (((a + b + c + d + e + f : ℕ) : ℤ) : ℚ) by push_cast; ring, Int.floor_intCast]
  rw [spinSixJSymbol, hf2, hf2, hf2, hf2, hf2, hf2, hs]
  simp only [mul_pow]
  have hI : (Complex.I ^ (-((a + b + c + d + e + f : ℕ) : ℤ))) ^ 2 =
      (-1) ^ (a + b + c + d + e + f) := by
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm, pow_mul, Complex.I_sq, ← inv_pow,
      inv_neg_one]
  rw [hI, spinTriangleCoefficient_sq v ha hb hc, spinTriangleCoefficient_sq v (ab := ea) (bc := ef)
      (ac := fa) (by omega) (by omega) hf,
    spinTriangleCoefficient_sq v (ab := bd) (bc := bf) (ac := df) (by omega) hb' (by omega),
    spinTriangleCoefficient_sq v (ab := de) (bc := ce) (ac := cd) (by omega) he (by omega)]
  rw [strandSq_rotate v ef fa ea, strandSq_rotate v df bd bf, strandSq_rotate v cd de ce,
    strandSq_rotate v bf df bd, strandSq_rotate v ce cd de]
  ring

/-- Three half-integer colours are admissible exactly when strands between them add up to their
doubles. -/
theorem isAdmissibleSpinTriple_iff_exists_strands {a b c : ℕ} :
    IsAdmissibleSpinTriple (a / 2) (b / 2) (c / 2) ↔
      ∃ i j l : ℕ, i + l = a ∧ i + j = b ∧ j + l = c := by
  constructor
  · rintro ⟨-, h1, h2, h3, n, hn⟩
    have e1 : c ≤ a + b := by exact_mod_cast (by linarith : (c : ℚ) ≤ a + b)
    have e2 : b ≤ a + c := by exact_mod_cast (by linarith : (b : ℚ) ≤ a + c)
    have e3 : a ≤ b + c := by exact_mod_cast (by linarith : (a : ℚ) ≤ b + c)
    have e4 : a + b + c = 2 * n := by exact_mod_cast (by linarith : (a : ℚ) + b + c = 2 * n)
    exact ⟨n - c, n - a, n - b, by omega, by omega, by omega⟩
  · rintro ⟨i, j, l, rfl, rfl, rfl⟩
    have hi : (0 : ℚ) ≤ i := i.cast_nonneg
    have hj : (0 : ℚ) ≤ j := j.cast_nonneg
    have hl : (0 : ℚ) ≤ l := l.cast_nonneg
    refine ⟨⟨i + l, i + j, j + l, by ring, by ring, by ring⟩, ?_, ?_, ?_, i + j + l, ?_⟩ <;>
      push_cast <;> linarith

variable {s : ℂˣ} (hq : ∀ n : ℕ, n ≠ 0 → QuantumGroup.qInt (s ^ 2) n ≠ 0)
  (h : ∀ n, IsFundamentalSummand (s ^ 2) (vermaQuotient (s ^ 2) n))

include hq

/-- **The quantum 6j-symbol of half-integer colours is the value of the tetrahedral graph**: for
vectors at the four nodes and at the opposite ones. -/
theorem normalisedSixJ_mul_eq_spinSixJSymbol_sq {a b c d e f : ℕ}
    (h₀ : IsAdmissibleSpinTriple (a / 2) (b / 2) (c / 2))
    (h₁ : IsAdmissibleSpinTriple (a / 2) (e / 2) (f / 2))
    (h₂ : IsAdmissibleSpinTriple (d / 2) (b / 2) (f / 2))
    (h₃ : IsAdmissibleSpinTriple (d / 2) (e / 2) (c / 2))
    (f₀ : multiplicitySpace (colour h) (a, true) (b, true) (c, true))
    (g₀ : multiplicitySpace (colour h) (c, false) (b, false) (a, false))
    (f₁ : multiplicitySpace (colour h) (c, false) (d, true) (e, true))
    (g₁ : multiplicitySpace (colour h) (e, false) (d, false) (c, true))
    (f₂ : multiplicitySpace (colour h) (e, false) (f, true) (a, false))
    (g₂ : multiplicitySpace (colour h) (a, true) (f, false) (e, true))
    (f₃ : multiplicitySpace (colour h) (f, false) (d, false) (b, false))
    (g₃ : multiplicitySpace (colour h) (b, true) (d, true) (f, true)) :
    normalisedSixJ ℂ (FundamentalCat.twist s) (colour h) (a := (a, true)) (b := (b, true))
          (c := (c, true)) (d := (d, true)) (e := (e, true)) (f := (f, true)) f₀ f₁ f₂ f₃ *
        normalisedSixJ ℂ (FundamentalCat.twist s) (colour h) (a := (a, true)) (b := (f, false))
          (c := (e, true)) (d := (d, false)) (e := (c, true)) (f := (b, false)) g₂ g₁ g₀ g₃ =
      (-1) ^ (a + b + c + d + e + f) *
        spinSixJSymbol (s ^ 2) (a / 2) (b / 2) (c / 2) (d / 2) (e / 2) (f / 2) ^ 2 *
        (multiplicityPairing ℂ (FundamentalCat.twist s) (colour h) (x := (a, true)) (y := (b, true))
            (z := (c, true)) f₀ g₀ *
          multiplicityPairing ℂ (FundamentalCat.twist s) (colour h) (x := (c, false))
            (y := (d, true)) (z := (e, true)) f₁ g₁ *
          multiplicityPairing ℂ (FundamentalCat.twist s) (colour h) (x := (e, false))
            (y := (f, true)) (z := (a, false)) f₂ g₂ *
          multiplicityPairing ℂ (FundamentalCat.twist s) (colour h) (x := (f, false))
            (y := (d, false)) (z := (b, false)) f₃ g₃) := by
  obtain ⟨ab, bc, ac, ha, hb, hc⟩ := isAdmissibleSpinTriple_iff_exists_strands.1 h₀
  obtain ⟨ea, ef, fa, ha', he', hf⟩ := isAdmissibleSpinTriple_iff_exists_strands.1 h₁
  obtain ⟨bd, bf, df, hd', hb', hf'⟩ := isAdmissibleSpinTriple_iff_exists_strands.1 h₂
  obtain ⟨de, ce, cd, hd, he, hc'⟩ := isAdmissibleSpinTriple_iff_exists_strands.1 h₃
  have e1 := spinSixJSymbol_sq (s ^ 2) (d := d) (cd := cd) (ce := ce) (de := de) (ea := ea)
    (ef := ef) (fa := fa) (bd := bd) (bf := bf) (df := df) ha hb hc (by omega) (by omega) he
    (by omega) hf
    (by omega) (by omega) (by omega) hb'
  rw [e1, ← mul_assoc (_ ^ _), ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact normalisedSixJ_mul hq h f₀ g₀ f₁ g₁ f₂ g₂ f₃ g₃ (cd := cd) (ce := ce) (de := de) (ea := ea)
    (ef := ef) (fa := fa) (bd := bd) (bf := bf) (df := df) ha hb hc (by omega) (by omega) he
    (by omega) hf (by omega) (by omega) (by omega) hb'

end FurtherTheory.QuantumSixJ
