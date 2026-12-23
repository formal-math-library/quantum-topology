/-
The signs of pairs of limits if the two operators change places.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangedCopies
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LineEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairSigns

/-!
# Pairs of limits which are exchanged

Two operators over a line stand beside each other, and then they change places, while the complex
structure becomes the opposite one.  The product of the signs of two pairs of limits changes by a
sign, which depends on the index.  In particular the signs of two limits of one operator do not
depend on their order, as long as the index is zero.

## Main results

* `FurtherProofs.InstantonKnot.ArePartnerPaths.swap`: partners change places.
* `FurtherProofs.InstantonKnot.ArePairSigns.mul_eq_mul_of_swap`: **two operators** which change
  places.
* `FurtherProofs.InstantonKnot.ArePairSigns.apply_eq_mul_apply_swap`: the order of two limits.
-/

open private isBelow_of_columns IsComplexFor.linearised_const from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LineEnds
open private isBelow_withoutBorder from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledOperators
open private arrowCongr_conjugateTerm from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangedCopies

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R : PathOperator H} {R' : PathOperator H'}
  {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
  {J' C' : WithLp 2 (H' × H) →L[ℝ] WithLp 2 (H' × H)}

/-- **Partners change places** if the complex structure becomes the opposite one. -/
theorem ArePartnerPaths.swap {p : unitInterval → H →L[ℝ] H} {q : unitInterval → H' →L[ℝ] H'}
    (h : ArePartnerPaths R R' J C p q) (hJ : IsComplexFor (greenSum R R') J C)
    (hJ' : IsComplexFor (greenSum R' R) J' C')
    (hJJ' : (swapCopies H H').arrowCongr (swapCopies H H') J = -J')
    (hCC' : (swapCopies H H').arrowCongr (swapCopies H H') C = -C') :
    ArePartnerPaths R' R J' C' q p where
  continuous_fst := h.continuous_snd
  continuous_snd := h.continuous_fst
  isInvertible_fst := h.isInvertible_snd
  isInvertible_snd := h.isInvertible_fst
  isLinearBeside z := by
    have h1 := h.isLinearBeside z
    rw [greenTogether_withoutBorder, IsComplexFor.linearised_const hJ] at h1
    rw [greenTogether_withoutBorder, IsComplexFor.linearised_const hJ']
    refine isBelow_withoutBorder ?_
    have h2 (β : H →L[ℝ] H) (β' : H' →L[ℝ] H') : (swapCopies H H').arrowCongr (swapCopies H H')
        (linearTerm J C z (termSum β β')) = linearTerm J' C' z (termSum β' β) := by
      have h3 : (swapCopies H H').arrowCongr (swapCopies H H') (termSum β β') = termSum β' β := rfl
      simp only [linearTerm, AffineMap.lineMap_apply_module', map_add, map_smul, map_sub,
        arrowCongr_conjugateTerm, hJJ', hCC', conjugateTerm_neg, h3]
    have h3 := operatorEquiv_greenOperator (A := swapCopies H H') (R := greenSum R R')
      (b := .const ℝ (linearTerm J C z (termSum (p 1) (q 1))))
      (b' := .const ℝ (linearTerm J' C' z (termSum (q 1) (p 1)))) fun _ => (h2 _ _).symm
    rw [operatorEquiv_swapCopies] at h3
    exact h3 ▸ (isBelow_of_columns h1).comp_comp _ _

variable {𝓛 𝓜 : Type*} {σ : ℝ} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}

/-- The signs of direct sums of operators whose indices are even. -/
private theorem AreSumsOfSigns.apply_greenTogether {β' : 𝓛 → H' →L[ℝ] H'}
    {τ' : 𝓛 → 𝓛 → BorderFunction (SquarePaths H') (SquarePaths H')} {τ : 𝓛 → 𝓛 →
      BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}
    (h : AreSumsOfSigns R R' σ β β' τ₀ τ' τ) {s t : 𝓛} {k l m n : ℕ}
    {S : SquarePaths H × (Fin k → ℝ) →L[ℝ] SquarePaths H × (Fin l → ℝ)}
    {T : SquarePaths H' × (Fin m → ℝ) →L[ℝ] SquarePaths H' × (Fin n → ℝ)}
    (hS : corner S ∈ greenHull σ R (β s) (β t)) (hT : corner T ∈ greenHull σ R' (β' s) (β' t))
    (iS : S.IsInvertible) (iT : T.IsInvertible) (hkl : Even (k + l)) (hmn : Even (m + n)) :
    τ s t (greenTogether S T) = τ₀ s t S * τ' s t T := by
  obtain ⟨e, d, he, -, h⟩ := h
  rw [h hS hT iS iT, ← he s t hS iS, ZMod.natCast_eq_zero_iff_even.2 hkl, mul_zero, ZMod.val_zero,
    pow_zero, one_mul, (hmn.mul_left k).neg_one_pow, one_mul]

variable [CompleteSpace H] [CompleteSpace H'] {hσ : σ * σ = 1} {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 →
    BorderFunction (SquarePaths (WithLp 2 (H × H'))) (SquarePaths (WithLp 2 (H × H')))}
  {υ : 𝓜 × 𝓛 → 𝓜 × 𝓛 →
    BorderFunction (SquarePaths (WithLp 2 (H' × H))) (SquarePaths (WithLp 2 (H' × H)))}
  {E : LimitPath β → LimitPath β' → ℤ} {E' : LimitPath β' → LimitPath β → ℤ}

/-- **The product of the signs of two pairs of limits** if the two operators change places and the
complex structure becomes the opposite one.  The indices `2 * m` and `2 * n` belong to the operators
between the limits. -/
theorem ArePairSigns.mul_eq_mul_of_swap (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
    (h' : ArePairSigns hσ R' R J' C' β' β τ' τ₀ υ E')
    (hJ : (swapCopies H H').arrowCongr (swapCopies H H') J = -J')
    (hC : (swapCopies H H').arrowCongr (swapCopies H H') C = -C') {p p' : LimitPath β}
    {q q' : LimitPath β'} (hp : ArePartnerPaths R R' J C p.1.2 q.1.2)
    (hp' : ArePartnerPaths R R' J C p'.1.2 q'.1.2) {S : PathOperator H} {T : PathOperator H'}
    (hS : S ∈ greenHull σ R (β p.1.1) (β p'.1.1)) (hT : T ∈ greenHull σ R' (β' q.1.1) (β' q'.1.1))
    {m n : ℤ} (hm : S.toLinearMap.index = 2 * m) (hn : T.toLinearMap.index = 2 * n) :
    (m + n).negOnePow * (E p q * E p' q') = E' q p * E' q' p' := by
  have hc := h.isGreenLine_left.isSignedLine.isOperatorClass p.1.1 p'.1.1
  have hc' := h.isGreenLine_right.isSignedLine.isOperatorClass q.1.1 q'.1.1
  obtain ⟨k, l, S', hS', iS⟩ := hc.exists_isInvertible
  obtain ⟨k', l', T', hT', iT⟩ := hc'.exists_isInvertible
  have h1 := (hc.isFredholm_index hS' iS hS).2.symm.trans hm
  have h2 := (hc'.isFredholm_index hT' iT hT).2.symm.trans hn
  refine (h.isPathRatio hp hp').eq_of_swap
    (h'.isPathRatio (hp.swap h.isComplexFor h'.isComplexFor hJ hC)
      (hp'.swap h.isComplexFor h'.isComplexFor hJ hC)) h.isComplexFor hJ hC (S := S') (T := T')
    (by rwa [p.2, p'.2]) (by rwa [q.2, q'.2]) iS iT (by linear_combination h1 + h2) ?_
  have e : Even (k + l) := ⟨(k + m).toNat, by omega⟩
  have e' : Even (k' + l') := ⟨(k' + n).toNat, by omega⟩
  have h3 : Even (k * k' + l * l') := by
    rw [Nat.even_add, Nat.even_mul, Nat.even_mul, Nat.even_add.1 e, Nat.even_add.1 e']
  rw [h.areSumsOfSigns.apply_greenTogether (s := (p.1.1, q.1.1)) (t := (p'.1.1, q'.1.1)) hS' hT' iS
    iT e e', h'.areSumsOfSigns.apply_greenTogether (s := (q.1.1, p.1.1)) (t := (q'.1.1, p'.1.1)) hT'
    hS' iT iS e' e, h3.neg_one_pow, one_mul, mul_comm]

/-- **The order of two limits**, if the operators between them have the index `2 * m`. -/
theorem ArePairSigns.apply_eq_mul_apply_swap {J C : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    {τ : 𝓛 × 𝓛 → 𝓛 × 𝓛 →
      BorderFunction (SquarePaths (WithLp 2 (H × H))) (SquarePaths (WithLp 2 (H × H)))}
    {E : LimitPath β → LimitPath β → ℤ} (h : ArePairSigns hσ R R J C β β τ₀ τ₀ τ E)
    (hJ : (swapCopies H H).arrowCongr (swapCopies H H) J = -J)
    (hC : (swapCopies H H).arrowCongr (swapCopies H H) C = -C) {p q : LimitPath β}
    (hp : ArePartnerPaths R R J C p.1.2 p.1.2) (hq : ArePartnerPaths R R J C p.1.2 q.1.2)
    {T : PathOperator H} (hT : T ∈ greenHull σ R (β q.1.1) (β p.1.1)) {m : ℤ}
    (hm : T.toLinearMap.index = 2 * m) : E p q = m.negOnePow * E q p := by
  obtain ⟨e, he⟩ := h.isGreenLine_left.isInvertible p.1.1
  have h1 := h.mul_eq_mul_of_swap h hJ hC hq hp (subset_hull _ (const_mem_greenOperators σ R _)) hT
    (m := 0) (he ▸ e.toLinearEquiv.index_eq_zero) hm
  have h2 := h.mul_self p p
  have h3 := congrArg Units.val (Int.units_mul_self m.negOnePow)
  push_cast at h3
  rw [zero_add] at h1
  linear_combination m.negOnePow * E p p * h1 - E p q * E p p * E p p * h3 -
    (E p q - m.negOnePow * E q p) * h2

end FurtherProofs.InstantonKnot
