/-
Signed weights of elementary pieces from the parities of their circles.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.OpenWeight
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylEvents

/-!
# From parities to differences of variables

A piece between two coloured webs of words changes neither the monochrome surfaces nor, away from
few pairs of pigments, the bichrome ones.  When for every pair of pigments the circles with the
references below and the change of the gauge have a known parity, its weight times the gauge above
is the gauge below times a product over those few pairs; for a pair with `j` at the left and `i`
at the right, a parity that is odd exactly in this case turns `x_min - x_max` into
`x_left - x_right`.

* `GlFoam.Vinyl.gaugeSign`: the sign of a gauge.
* `GlFoam.Vinyl.pairFactor`: the factor of one pair.
* `GlFoam.Colouring.openWeight_mul_gaugeSign`: the weight from the parities.
* `GlFoam.Vinyl.pairFactor_eq_sub`: the factor as a signed difference.
* `GlFoam.Vinyl.prod_pairFactor_eq`: the product when one pair alone changes.
-/

namespace GlFoam

variable {N : ℕ}

namespace Vinyl

/-- The sign of a gauge that gives an integer to every pair of pigments. -/
noncomputable def gaugeSign (g : Fin N → Fin N → ℤ) :
    FractionRing (MvPolynomial (Fin N) ℤ) :=
  (-1) ^ ∑ p ∈ pigmentPairs N, g p.1 p.2

/-- The factor `(-1) ^ δ / (x_i - x_j) ^ d` of a pair. -/
noncomputable def pairFactor (δ d : ℤ) (i j : Fin N) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  (-1) ^ δ / algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X i - MvPolynomial.X j) ^ d

/-- With no occurrence at either side the factor of a pair is one. -/
@[simp]
theorem pairFactor_zero (i j : Fin N) : pairFactor 0 0 i j = 1 := by
  simp [pairFactor]

/-- For two different pigments at the left and at the right the factor with exponent `-1`, odd
exactly when the left one is the later, is the difference of their variables. -/
theorem pairFactor_eq_sub {u v : Fin N} (huv : u ≠ v) :
    pairFactor (if v < u then 1 else 0) (-1) (min u v) (max u v) =
      algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X u - MvPolynomial.X v) := by
  rcases lt_or_gt_of_ne huv with h | h
  · simp [pairFactor, h.not_gt, min_eq_left h.le, max_eq_right h.le]
  · simp [pairFactor, h, min_eq_right h.le, max_eq_left h.le]

/-- If nothing happens away from one pair of different pigments, one factor is left. -/
theorem prod_pairFactor_eq {u v : Fin N} (huv : u ≠ v) {δ d : Fin N → Fin N → ℤ}
    (h : ∀ i j, i < j → ¬ (i = min u v ∧ j = max u v) → δ i j = 0 ∧ d i j = 0) :
    ∏ p ∈ pigmentPairs N, pairFactor (δ p.1 p.2) (d p.1 p.2) p.1 p.2 =
      pairFactor (δ (min u v) (max u v)) (d (min u v) (max u v)) (min u v) (max u v) := by
  refine Finset.prod_eq_single (min u v, max u v) (fun p hp hne => ?_) fun hp => ?_
  · obtain ⟨h₁, h₂⟩ := h p.1 p.2 (Finset.mem_filter.1 hp).2 fun e => hne (Prod.ext e.1 e.2)
    rw [h₁, h₂, pairFactor_zero]
  · refine absurd ?_ hp
    simp [pigmentPairs, huv.symm]

end Vinyl

open Vinyl

/-- **The weight from the parities.**  If the monochrome surfaces do not change and, for every
pair, `d` is the change of its bichrome surface halved and the circles, the references below, the
change of the gauge and `δ` are even together, then the weight times the gauge above is the gauge
below times the product of the factors of the pairs. -/
theorem Colouring.openWeight_mul_gaugeSign {F : Foam ((ℝ × ℝ) × ℝ)} (c : Colouring N F)
    {L₀ L₁ : LevelData N} {g₀ g₁ δ d : Fin N → Fin N → ℤ}
    (hmono : ∀ i, (eulerChar F.vertex (c.monochrome i) + L₁.mono i - L₀.mono i) / 2 = 0)
    (hbi : ∀ i j, i < j →
      (eulerChar F.vertex (c.bichrome i j) + L₁.bi i j - L₀.bi i j) / 2 = d i j)
    (hsign : ∀ i j, i < j → Even ((c.openCircleCount i j (L₀.refs i j) (L₁.refs i j) : ℤ) +
      (L₀.refs i j).card + (g₁ i j - g₀ i j) + δ i j)) :
    c.openWeight L₀ L₁ * gaugeSign g₁ =
      gaugeSign g₀ * ∏ p ∈ pigmentPairs N, pairFactor (δ p.1 p.2) (d p.1 p.2) p.1 p.2 := by
  have hne : (-1 : FractionRing (MvPolynomial (Fin N) ℤ)) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hden : c.openDenominator L₀ L₁ = ∏ p ∈ pigmentPairs N,
      algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^
        d p.1 p.2 :=
    Finset.prod_congr rfl fun p hp => by rw [hbi p.1 p.2 (Finset.mem_filter.1 hp).2]
  have hexp : Even ((c.openSign L₀ L₁ + ∑ p ∈ pigmentPairs N, g₁ p.1 p.2) -
      ((∑ p ∈ pigmentPairs N, g₀ p.1 p.2) + ∑ p ∈ pigmentPairs N, δ p.1 p.2)) := by
    simp only [Colouring.openSign, hmono, mul_zero, Finset.sum_const_zero, zero_add]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.even_sum _ fun p hp => ?_
    obtain ⟨k, hk⟩ := hsign p.1 p.2 (Finset.mem_filter.1 hp).2
    refine ⟨k - δ p.1 p.2, ?_⟩
    push_cast
    omega
  have hpow : (-1 : FractionRing (MvPolynomial (Fin N) ℤ)) ^
      (c.openSign L₀ L₁ + ∑ p ∈ pigmentPairs N, g₁ p.1 p.2) =
      (-1) ^ ((∑ p ∈ pigmentPairs N, g₀ p.1 p.2) + ∑ p ∈ pigmentPairs N, δ p.1 p.2) := by
    obtain ⟨k, hk⟩ := hexp
    rw [show c.openSign L₀ L₁ + ∑ p ∈ pigmentPairs N, g₁ p.1 p.2 =
      ((∑ p ∈ pigmentPairs N, g₀ p.1 p.2) + ∑ p ∈ pigmentPairs N, δ p.1 p.2) + (k + k) by omega,
      zpow_add₀ hne, Even.neg_one_zpow ⟨k, rfl⟩, mul_one]
  simp only [pairFactor, Finset.prod_div_distrib]
  rw [Colouring.openWeight, hden, gaugeSign, gaugeSign, div_mul_eq_mul_div, ← zpow_add₀ hne,
    hpow, zpow_add₀ hne, mul_div_assoc]
  congr 2
  induction pigmentPairs N using Finset.cons_induction with
  | empty => simp
  | cons p s hp ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ hne, ih]

end GlFoam
