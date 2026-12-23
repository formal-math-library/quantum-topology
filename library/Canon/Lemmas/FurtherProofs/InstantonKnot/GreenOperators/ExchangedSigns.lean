/-
The signs of pairs of limits after both operators have changed places.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LinearSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeStructures
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SecondRatios

/-!
# Signs after an exchange

Two operators over a line stand beside each other. They change places, and the complex structure
becomes the opposite one. If two limits of the second operator now have the same sign beside a limit
of the first one, then they have had it before, up to signs of their degrees.

## Main result

* `FurtherProofs.InstantonKnot.ArePairSigns.exists_swap`: **the signs after the exchange.**
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {𝓛 𝓜 : Type*} {σ : ℝ}
  {hσ : σ * σ = 1} {R : PathOperator H} {R' : PathOperator H'}
  {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (H × H')))
    (SquarePaths (WithLp 2 (H × H')))} {E : LimitPath β → LimitPath β' → ℤ}

/-- **The signs after the exchange** of both operators. Partners stay partners. If two limits of the
second operator have the same sign then, they have the same sign `e` before, up to signs of their
degrees `i` and `j`. -/
theorem ArePairSigns.exists_swap (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E) : ∃ C' υ E',
    ArePairSigns hσ R' R (-(swapCopies H H').arrowCongr (swapCopies H H') J) C' β' β τ' τ₀ υ E' ∧
      (∀ {p q}, ArePartnerPaths R R' J C p q ↔
        ArePartnerPaths R' R (-(swapCopies H H').arrowCongr (swapCopies H H') J) C' q p) ∧
      ∀ {p : LimitPath β} {q q' : LimitPath β'}, ArePartnerPaths R R' J C p.1.2 q.1.2 →
        ArePartnerPaths R R' J C p.1.2 q'.1.2 → E' q' p = E' q p → ∀ {T : PathOperator H'} {i j : ℤ}
          {e : ℤˣ}, T ∈ greenHull σ R' (β' q.1.1) (β' q'.1.1) → T.toLinearMap.index = i - j →
            E p q = ((i / 2).negOnePow * e : ℤˣ) → E p q' = ((j / 2).negOnePow * e : ℤˣ) := by
  have hc : IsComplexFor (greenSum R' R) (-(swapCopies H H').arrowCongr (swapCopies H H') J)
      (-(swapCopies H H').arrowCongr (swapCopies H H') C) :=
    operatorEquiv_swapCopies R R' ▸ (h.isComplexFor.congr (swapCopies H H')).neg
  have h0 (K : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')) :
      (swapCopies H' H).arrowCongr (swapCopies H' H)
        (-(swapCopies H H').arrowCongr (swapCopies H H') K) = -K := by
    rw [map_neg]
    rfl
  obtain ⟨υ, E', hE⟩ := h.isGreenLine_right.exists_arePairSigns h.isGreenLine_left hc
  refine ⟨_, υ, E', hE, fun {p q} => ⟨fun hp =>
    hp.swap h.isComplexFor hc (neg_neg _).symm (neg_neg _).symm, fun hp =>
    hp.swap hc h.isComplexFor (h0 J) (h0 C)⟩, fun {p q q'} hq hq' he {T i j e} hT hi h1 => ?_⟩
  obtain ⟨e', h2⟩ : ∃ e' : ℤˣ, E p q' = ((j / 2).negOnePow * e' : ℤˣ) := by
    refine ⟨(j / 2).negOnePow * .mkOfMulEqOne _ _ (h.mul_self p q'), ?_⟩
    rw [← mul_assoc, Int.units_mul_self, one_mul]
    rfl
  have h3 := h.mul_eq_of_swap hE (neg_neg _).symm (neg_neg _).symm hq hq' hT hi h1 h2
  rw [he, hE.mul_self, eq_comm, Units.val_eq_one, mul_eq_one_iff_eq_inv,
    Int.units_inv_eq_self] at h3
  rw [h2, h3]

end FurtherProofs.InstantonKnot
