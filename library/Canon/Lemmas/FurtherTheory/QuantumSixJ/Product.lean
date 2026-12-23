/-
The product of the 6j-symbols of opposite vectors for quantum `sl₂`.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Racah
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Weyl

/-!
# The product of the 6j-symbols of opposite vectors

The tetrahedral graphs of four vectors and of four vectors of the opposite nodes multiply to the
square of Racah's sum, times the pairings of the vectors and four quotients of factorials.

## Main definitions

* `FurtherTheory.QuantumSixJ.strandSq`: the quotient of factorials of a node.

## Main results

* `FurtherTheory.QuantumSixJ.normalisedSixJ_mul`
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumSl2 TensorCat

noncomputable section

namespace FurtherTheory.QuantumSixJ

variable {s : ℂˣ} (hq : ∀ n : ℕ, n ≠ 0 → QuantumGroup.qInt (s ^ 2) n ≠ 0)
  (h : ∀ n, IsFundamentalSummand (s ^ 2) (vermaQuotient (s ^ 2) n))

/-- The square of the triangle coefficient, in the numbers of strands at a node. -/
def strandSq (q : ℂˣ) (i j l : ℕ) : ℂ :=
  fac q i * fac q j * fac q l * ifac q (i + j + l + 1)

include hq

/-- **The product of the 6j-symbols of opposite vectors.** -/
theorem normalisedSixJ_mul {a b c d e f : ℕ}
    (f₀ : multiplicitySpace (colour h) (a, true) (b, true) (c, true))
    (g₀ : multiplicitySpace (colour h) (c, false) (b, false) (a, false))
    (f₁ : multiplicitySpace (colour h) (c, false) (d, true) (e, true))
    (g₁ : multiplicitySpace (colour h) (e, false) (d, false) (c, true))
    (f₂ : multiplicitySpace (colour h) (e, false) (f, true) (a, false))
    (g₂ : multiplicitySpace (colour h) (a, true) (f, false) (e, true))
    (f₃ : multiplicitySpace (colour h) (f, false) (d, false) (b, false))
    (g₃ : multiplicitySpace (colour h) (b, true) (d, true) (f, true))
    {ab ac bc cd ce de ea ef fa bd bf df : ℕ} (ha : ab + ac = a) (hb : ab + bc = b)
    (hc : bc + ac = c) (hc' : cd + ce = c) (hd : cd + de = d) (he : de + ce = e) (he' : ef + ea = e)
    (hf : ef + fa = f) (ha' : fa + ea = a) (hf' : df + bf = f) (hd' : df + bd = d)
    (hb' : bd + bf = b) :
    normalisedSixJ ℂ (FundamentalCat.twist s) (colour h) (a := (a, true)) (b := (b, true))
          (c := (c, true)) (d := (d, true)) (e := (e, true)) (f := (f, true)) f₀ f₁ f₂ f₃ *
        normalisedSixJ ℂ (FundamentalCat.twist s) (colour h) (a := (a, true)) (b := (f, false))
          (c := (e, true)) (d := (d, false)) (e := (c, true)) (f := (b, false)) g₂ g₁ g₀ g₃ =
      sixJSymbol (s ^ 2) a b c d e f ^ 2 * (strandSq (s ^ 2) ab bc ac * strandSq (s ^ 2) cd de ce *
        strandSq (s ^ 2) ef fa ea * strandSq (s ^ 2) df bd bf) *
        (multiplicityPairing ℂ (FundamentalCat.twist s) (colour h) (x := (a, true)) (y := (b, true))
            (z := (c, true)) f₀ g₀ *
          multiplicityPairing ℂ (FundamentalCat.twist s) (colour h) (x := (c, false))
            (y := (d, true)) (z := (e, true)) f₁ g₁ *
          multiplicityPairing ℂ (FundamentalCat.twist s) (colour h) (x := (e, false))
            (y := (f, true)) (z := (a, false)) f₂ g₂ *
          multiplicityPairing ℂ (FundamentalCat.twist s) (colour h) (x := (f, false))
            (y := (d, false)) (z := (b, false)) f₃ g₃) := by
  have J₁ := normalisedSixJ_weyl hq h (a := (a, true)) (b := (b, true))
    (c := (c, true)) (d := (d, true)) (e := (e, true)) (f := (f, true)) f₀ f₁ f₂ f₃ ha hb hc hc' hd
    he he' hf ha' hf' hd' hb'
  have J₂ := normalisedSixJ_weyl hq h (a := (a, true)) (b := (f, false))
    (c := (e, true)) (d := (d, false)) (e := (c, true)) (f := (b, false)) g₂ g₁ g₀ g₃
    (ab := fa) (ac := ea) (bc := ef) (cd := de) (ce := ce) (de := cd) (ea := ac) (ef := bc)
    (fa := ab) (bd := df) (bf := bf) (df := bd) ha' ((add_comm _ _).trans hf) he' he
    ((add_comm _ _).trans hd) hc' hc ((add_comm _ _).trans hb) ha hb' ((add_comm _ _).trans hd') hf'
  have P₀ := multiplicityPairing_weyl hq h (x := (a, true)) (y := (b, true)) (z := (c, true)) f₀ g₀
    ha hb hc
  have P₁ := multiplicityPairing_weyl hq h (x := (c, false)) (y := (d, true)) (z := (e, true)) f₁ g₁
    hc' hd he
  have P₂ := multiplicityPairing_weyl hq h (x := (e, false)) (y := (f, true)) (z := (a, false)) f₂
    g₂ he' hf ha'
  have P₃ := multiplicityPairing_weyl hq h (x := (f, false)) (y := (d, false)) (z := (b, false)) f₃
    g₃ hf' hd' hb'
  have hR : sixJSymbol (s ^ 2) a b c d e f ^ 2 =
      ((-1) ^ (ce + fa + bd + de) * strandSum (s ^ 2) ab ce de ea ef fa bd) *
        ((-1) ^ (ce + ab + df + cd) * strandSum (s ^ 2) fa ce cd ac bc ab df) := by
    rw [sq]
    nth_rw 2 [← sixJSymbol_symm]
    rw [sixJSymbol_eq (s ^ 2) ha hb hc hc' hd he he' hf ha' hf' hd' hb',
      sixJSymbol_eq (s ^ 2) (ab := fa) (ac := ea) (bc := ef) (cd := de) (ce := ce) (de := cd)
        (ea := ac) (ef := bc) (fa := ab) (bd := df) (bf := bf) (df := bd) ha' (by omega) he' he
        (by omega) hc' (by omega) (by omega) ha (by omega) (by omega) (by omega)]
  simp only [legSign, if_true, Bool.false_eq_true, if_false, mul_one] at J₁ J₂ P₀ P₁ P₂ P₃
  rw [hR]
  refine (congrArg₂ (· * ·) J₁ J₂).trans (Eq.trans ?_ (congrArg (_ * ·) (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) P₀ P₁) P₂) P₃)).symm)
  have e1 := fac_mul_ifac hq (show (0 : ℤ) ≤ ab + bc + ac + 1 by omega)
  have e2 := fac_mul_ifac hq (show (0 : ℤ) ≤ cd + de + ce + 1 by omega)
  have e3 := fac_mul_ifac hq (show (0 : ℤ) ≤ ef + fa + ea + 1 by omega)
  have e4 := fac_mul_ifac hq (show (0 : ℤ) ≤ df + bd + bf + 1 by omega)
  have hS : (-1 : ℂ) ^ (ab + cd + c + e + f) *
      ((-1) ^ a * (-1) ^ b * (-1) ^ c * (-1) ^ d * (-1) ^ e * (-1) ^ f) *
      (-1) ^ (fa + de + e + c + b) * ((-1) ^ a * (-1) ^ e * (-1) ^ c) =
      (-1) ^ (ce + fa + bd + de) * (-1) ^ (ce + ab + df + cd) * ((-1) ^ (ab + c) * ((-1) ^ a *
        (-1) ^ b * (-1) ^ c)) * ((-1) ^ (cd + e) * ((-1) ^ d * (-1) ^ e)) *
          ((-1) ^ (ef + a) * (-1) ^ f) * (-1) ^ (df + b) := by
    simp only [← pow_add]
    exact neg_one_pow_congr (by rw [Nat.even_iff, Nat.even_iff]; omega)
  have hE : (((s ^ 2) ^ (-(a : ℤ) - b - c - d - e - f - 2 * (ab * bc) - cd * ef - de * fa +
      bd * (bf - df)) : ℂˣ) : ℂ) * (((s ^ 2) ^ (-(a : ℤ) - f - e - d - c - b - 2 * (fa * ef) -
        de * bc - cd * ab + df * (bf - bd)) : ℂˣ) : ℂ) =
      (((s ^ 2) ^ (-(a : ℤ) - b - c - 2 * (ab * bc)) : ℂˣ) : ℂ) *
        (((s ^ 2) ^ (-(c : ℤ) - d - e - 2 * (cd * de)) : ℂˣ) : ℂ) *
        (((s ^ 2) ^ (-(e : ℤ) - f - a - 2 * (ef * fa)) : ℂˣ) : ℂ) *
        (((s ^ 2) ^ (-(f : ℤ) - d - b - 2 * (df * bd)) : ℂˣ) : ℂ) := by
    simp only [← val_zpow_add]
    congr 2
    rw [show (ef : ℤ) = bf + de - ab by omega, show (fa : ℤ) = bf + cd - bc by omega,
      show (bd : ℤ) = cd + de - df by omega]
    ring
  calc
    _ = ((-1 : ℂ) ^ (ab + cd + c + e + f) * ((-1) ^ a * (-1) ^ b * (-1) ^ c * (-1) ^ d * (-1) ^ e *
      (-1) ^ f) * (-1) ^ (fa + de + e + c + b) * ((-1) ^ a * (-1) ^ e * (-1) ^ c)) *
        ((((s ^ 2) ^ (-(a : ℤ) - b - c - d - e - f - 2 * (ab * bc) - cd * ef - de * fa +
      bd * (bf - df)) : ℂˣ) : ℂ) * (((s ^ 2) ^ (-(a : ℤ) - f - e - d - c - b - 2 * (fa * ef) -
        de * bc - cd * ab + df * (bf - bd)) : ℂˣ) : ℂ)) *
        ((fac (s ^ 2) (ab + bc + ac + 1) * ifac (s ^ 2) (ab + bc + ac + 1)) *
          (fac (s ^ 2) (cd + de + ce + 1) * ifac (s ^ 2) (cd + de + ce + 1)) *
          (fac (s ^ 2) (ef + fa + ea + 1) * ifac (s ^ 2) (ef + fa + ea + 1)) *
          (fac (s ^ 2) (df + bd + bf + 1) * ifac (s ^ 2) (df + bd + bf + 1))) *
        ((fac (s ^ 2) ac * fac (s ^ 2) ef * fac (s ^ 2) ea * fac (s ^ 2) ab * fac (s ^ 2) ce *
        fac (s ^ 2) bf * fac (s ^ 2) cd * fac (s ^ 2) df * (ifac (s ^ 2) c * ifac (s ^ 2) a *
          ifac (s ^ 2) e * ifac (s ^ 2) f)) * strandSum (s ^ 2) ab ce de ea ef fa bd *
        (corner h f₀ ab * corner h f₁ cd * corner h f₂ ef * corner h f₃ df) *
        (fac (s ^ 2) ea * fac (s ^ 2) bc * fac (s ^ 2) ac * fac (s ^ 2) fa * fac (s ^ 2) ce *
          fac (s ^ 2) bf * fac (s ^ 2) de * fac (s ^ 2) bd * (ifac (s ^ 2) e * ifac (s ^ 2) a *
            ifac (s ^ 2) c * ifac (s ^ 2) b)) * strandSum (s ^ 2) fa ce cd ac bc ab df *
        (corner h g₂ fa * corner h g₁ de * corner h g₀ bc * corner h g₃ bd)) := by
      rw [e1, e2, e3, e4]; ring
    _ = _ := by
      rw [hS, hE]
      simp only [strandSq]
      ring

end FurtherTheory.QuantumSixJ
