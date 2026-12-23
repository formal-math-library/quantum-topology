/-
The weight of a twisted colour is the value of an unknot with one twist.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.OmegaSlide
import Canon.Published2.KauffmanBracket.FramedUnknot

/-!
# The weight of a twisted colour

In the proof of the handle slide over a twisted curve the colour `m` has the weight
`[m + 1] A ^ (m ^ 2 + 2 m)`.  This is the official value of the unknot of colour `m` with the
framing `1`, so the weighted sum over the colours runs round a curve with one positive twist.
-/

namespace Published2.Links.StrandShift

open Polynomial

/-- **The weight of the colour `m` in the twist along a curve is the value of the unknot of colour
`m` with the framing `1`.** -/
theorem twistWeight_eq_framedUnknotValue {K : Type*} [Field K] (A : Kˣ) (m : ℕ) :
    Canon.StrandShift.twistWeight A m = KauffmanBracket.framedUnknotValue A 1 m := by
  have h := Canon.chebyshevS_eval_neg_eq_qInt (A ^ 2) m
  have hA : KauffmanBracket.unknotValue A =
      -(((A ^ 2 : Kˣ) : K) + (((A ^ 2)⁻¹ : Kˣ) : K)) := by
    rw [KauffmanBracket.unknotValue, ← inv_pow]
    push_cast
    ring
  have hs : ((-1 : K) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  rw [KauffmanBracket.framedUnknotValue, KauffmanBracket.colouredUnknotValue, hA, h, zpow_one,
    Canon.StrandShift.twistWeight]
  push_cast
  linear_combination -(A : K) ^ (m ^ 2 + 2 * m) * Canon.qInt (A ^ 2) (m + 1 : ℤ) * hs

end Published2.Links.StrandShift
