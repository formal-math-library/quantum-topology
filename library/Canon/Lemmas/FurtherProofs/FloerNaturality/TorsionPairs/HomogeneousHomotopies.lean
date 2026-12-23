/-
Homotopies between coefficients that keep degrees may be taken homogeneous.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Shift
import Canon.Lemmas.FurtherProofs.FloerNaturality.HomotopicCoefficients

/-!
# Homogeneous homotopies

Let the generators of two complexes carry rational degrees, which the differentials lower by one,
and let two families of coefficients keep them.  Of a homotopy between the two the part of degree
one is enough.  It has at most one multiplicity for each pair of generators, so it acts in every
flavour.

## Main results

* `FurtherProofs.FloerNaturality.AreHomotopicCoefficients.of_shiftsDegrees`: a homotopy in one
  flavour gives one in each.
-/

open HeegaardFloer FloerTheory.AbsoluteGrading
open FloerAnalysis.FlavourLevels (convolve)

namespace FurtherProofs.FloerNaturality

variable {R G G' : Type*} [CommRing R] {f f' : Flavour} {F F' : G → G' → ℤ → R}
  {a : G → G → ℤ → R} {b : G' → G' → ℤ → R} {δ : G → ℚ} {δ' : G' → ℚ}

/-- **A homotopy in one flavour gives one in each** when the differentials lower the degrees by one
and the coefficients keep them. -/
theorem AreHomotopicCoefficients.of_shiftsDegrees (h : AreHomotopicCoefficients f a b F F')
    (ha : ShiftsDegrees δ (fun x => δ x + 1) a) (hb : ShiftsDegrees δ' (fun y => δ' y + 1) b)
    (hF : ShiftsDegrees δ δ' F) (hF' : ShiftsDegrees δ δ' F') :
    AreHomotopicCoefficients f' a b F F' := by
  classical
  obtain ⟨h, hf, he⟩ := h
  refine ⟨fun x y n => if δ' y = δ x + 1 + 2 * n then h x y n else 0, ⟨fun x y n hn => ?_,
    fun _ x y => Set.Subsingleton.finite fun n hn n' hn' => ?_⟩, fun x y n => ?_⟩
  · simp only [hf.neg x y n hn, ite_self]
  · have e : ∀ {n : ℤ}, (if δ' y = δ x + 1 + 2 * n then h x y n else 0) ≠ 0 →
        δ' y = δ x + 1 + 2 * n := fun hn => by
      by_contra hne
      exact hn (if_neg hne)
    have := (e hn).symm.trans (e hn')
    exact_mod_cast mul_left_cancel₀ two_ne_zero (add_left_cancel this)
  · by_cases hd : δ' y = δ x + 2 * n
    · refine Eq.trans (congrArg₂ (· + ·) (congrArg _ (finsum_congr fun z => Finset.sum_congr rfl
        fun k _ => ?_)) (finsum_congr fun z => Finset.sum_congr rfl fun k _ => ?_)) (he x y n)
      · by_cases h0 : a x z k = 0
        · rw [h0, zero_mul, zero_mul]
        · have := ha x z k h0
          refine congrArg _ (if_pos ?_)
          push_cast
          linarith
      · by_cases h0 : b z y (n - k) = 0
        · rw [h0, mul_zero, mul_zero]
        · have := hb z y (n - k) h0
          push_cast at this
          refine congrArg (· * _) (if_pos ?_)
          linarith
    · have h₁ : F x y n = 0 := by_contra fun h0 => hd (hF x y n h0)
      have h₂ : F' x y n = 0 := by_contra fun h0 => hd (hF' x y n h0)
      have h₃ : convolve a (fun x y n => if δ' y = δ x + 1 + 2 * n then h x y n else 0) x y n =
          0 := finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero fun k _ => by
        by_contra h0
        have := ha x z k (left_ne_zero_of_mul h0)
        refine right_ne_zero_of_mul h0 (if_neg fun e => hd ?_)
        push_cast at e
        linarith
      have h₄ : convolve (fun x y n => if δ' y = δ x + 1 + 2 * n then h x y n else 0) b x y n =
          0 := finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero fun k _ => by
        by_contra h0
        have := hb z y (n - k) (right_ne_zero_of_mul h0)
        refine left_ne_zero_of_mul h0 (if_neg fun e => hd ?_)
        push_cast at this
        linarith
      rw [h₁, h₂, h₃, h₄]
      ring

end FurtherProofs.FloerNaturality
