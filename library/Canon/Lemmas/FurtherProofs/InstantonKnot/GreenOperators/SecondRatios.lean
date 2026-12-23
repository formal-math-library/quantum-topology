/-
The signs of two limits of the second operator, if the operators change places.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndOrder

/-!
# Limits of the second operator

Two operators over a line stand beside each other, and then they change places, while the complex
structure becomes the opposite one.  Two limits of the second operator keep their signs beside a
limit of the first one, up to signs of their degrees.

## Main result

* `FurtherProofs.InstantonKnot.ArePairSigns.mul_eq_of_swap`: **two limits of the second
  operator.**
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {𝓛 𝓜 : Type*} {σ : ℝ}
  {hσ : σ * σ = 1} {R : PathOperator H} {R' : PathOperator H'}
  {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
  {J' C' : WithLp 2 (H' × H) →L[ℝ] WithLp 2 (H' × H)} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (H × H')))
    (SquarePaths (WithLp 2 (H × H')))}
  {υ : 𝓜 × 𝓛 → 𝓜 × 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H' × H)))
    (SquarePaths (WithLp 2 (H' × H)))}
  {E : LimitPath β → LimitPath β' → ℤ} {E' : LimitPath β' → LimitPath β → ℤ}

/-- **Two limits of the second operator** have the signs `e` and `e'`, up to signs of their degrees
`i` and `j`.  The difference of the degrees is the index of operators between them. -/
theorem ArePairSigns.mul_eq_of_swap (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
    (h' : ArePairSigns hσ R' R J' C' β' β τ' τ₀ υ E')
    (hJ : (swapCopies H H').arrowCongr (swapCopies H H') J = -J')
    (hC : (swapCopies H H').arrowCongr (swapCopies H H') C = -C') {p : LimitPath β}
    {q q' : LimitPath β'} (hq : ArePartnerPaths R R' J C p.1.2 q.1.2)
    (hq' : ArePartnerPaths R R' J C p.1.2 q'.1.2) {T : PathOperator H'}
    (hT : T ∈ greenHull σ R' (β' q.1.1) (β' q'.1.1)) {i j : ℤ} (hi : T.toLinearMap.index = i - j)
    {e e' : ℤˣ} (he : E p q = ((i / 2).negOnePow * e : ℤˣ))
    (he' : E p q' = ((j / 2).negOnePow * e' : ℤˣ)) : E' q p * E' q' p = (e * e' : ℤˣ) := by
  have h1 (q : LimitPath β') (hq : ArePartnerPaths R R' J C p.1.2 q.1.2) :=
    hq.swap h.isComplexFor h'.isComplexFor hJ hC
  have h2 := (h1 q hq).hasParity (h1 q' hq') h'.isComplexFor hσ h.isGreenLine_right.isGreen
    h.isGreenLine_left.isGreen
  rw [q.2, q'.2] at h2
  have hc := h.isGreenLine_right.isSignedLine.isOperatorClass q.1.1 q'.1.1
  obtain ⟨k, l, S, hS, iS⟩ := hc.exists_isInvertible
  have h3 := (hc.isFredholm_index hS iS hT).2.symm.trans hi
  obtain ⟨m, hm⟩ : Even (i - j) := by
    rw [← h3, Int.even_sub, Int.even_coe_nat, Int.even_coe_nat]
    exact (Nat.even_add.1 (ZMod.natCast_eq_zero_iff_even.1 (h2 hS iS))).symm
  rw [← two_mul] at hm
  obtain ⟨f, hf⟩ := h.isGreenLine_left.isInvertible p.1.1
  rw [← h.mul_eq_mul_of_swap h' hJ hC hq hq' (subset_hull _ (const_mem_greenOperators σ R _)) hT
    (m := 0) (hf ▸ f.toLinearEquiv.index_eq_zero) (hi.trans hm), zero_add, he, he',
    show i / 2 = j / 2 + m by omega, Int.negOnePow_add]
  have h4 := congrArg Units.val (Int.units_mul_self (j / 2).negOnePow)
  have h5 := congrArg Units.val (Int.units_mul_self m.negOnePow)
  push_cast at h4 h5 ⊢
  linear_combination e * e' * (h4 + (j / 2).negOnePow * (j / 2).negOnePow * h5)

end FurtherProofs.InstantonKnot
