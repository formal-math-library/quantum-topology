/-
The constant term of the evaluation of a gl₃ foam.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovImageSign
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovParity
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The value of a `gl₃` foam at zero

The evaluation of a closed `gl₃` foam with dots on its facets of thickness one and two has a
constant term.  Up to sign it is the value that Khovanov gives to the foam.

## Main results

* `GlFoam.Foam.exists_constantCoeff_eq`: the constant term.
-/

namespace GlFoam

open Triangulation MvPolynomial

variable {F : Foam ((ℝ × ℝ) × ℝ)} {T : ℕ} {e : Fin T ≃ {t // F.thinSign t ≠ 0}}

/-- **The constant term of a closed foam** with dots on its facets of thickness one and two. -/
theorem Foam.exists_constantCoeff_eq (he : F.IsEmbedded id) (hF : F.IsClosed)
    (h3 : ∀ f, F.thickness f ≤ 3) (h : KhovanovFoam.IsComplex (F.thinVertex e)) (m : Fin T → ℕ) :
    ∃ p : MvPolynomial (Fin 3) ℤ, algebraMap _ (FractionRing (MvPolynomial (Fin 3) ℤ)) p =
        ∑ c : Colouring 3 F, (-1) ^ c.sign *
          ((∏ t, KhovanovFoam.PreFoam.root (c.thinColour (e t)) ^ m t) / c.denominator) ∧
      constantCoeff p = (eulerChar F.vertex (Colouring.fullPart (F := F)) + ∑ t, m t).negOnePow *
        KhovanovFoam.value (F.thinVertex e) m := by
  obtain ⟨p, hp, h0⟩ := KhovanovFoam.exists_constantCoeff_eq_value h (fun s hs => by
    rcases thinVertex_cases e h3 s with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · have := hF.regular_or_binding (thinSide e s)
      unfold IsBoundary Triangulation.IsRegular IsBinding at *
      omega
    · unfold IsBoundary Triangulation.IsRegular at *
      omega
    · unfold IsBoundary IsBinding at *
      omega) m
  refine ⟨(F.signShift e).negOnePow * p, ?_, ?_⟩
  · rw [sum_colouring_eq_colourSum he hF h3 m, map_mul, hp, map_intCast]
    rcases Int.even_or_odd (F.signShift e) with h | h
    · rw [Int.negOnePow_even _ h, h.neg_one_zpow]
      simp
    · rw [Int.negOnePow_odd _ h, h.neg_one_zpow]
      simp
  · have h1 := KhovanovFoam.neg_one_pow_card_mul_value (F.thinVertex e) m
    rw [← Int.coe_negOnePow_natCast, ← Int.coe_negOnePow_natCast] at h1
    rw [map_mul, h0, map_intCast, signShift, Int.negOnePow_add, Int.negOnePow_add, Units.val_mul,
      Units.val_mul, Int.cast_mul, mul_assoc, mul_assoc, ← h1]
    rfl

end GlFoam
