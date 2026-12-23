/-
The order of two ends in the signs of pairs of limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangedPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovingPairs

/-!
# The order of two ends

The signs of two limits of one operator depend on their order by a sign, which comes from the index
of operators between them.  If the index is the difference of two degrees, then this sign is a
product of a sign of the first degree and one of the second.

## Main results

* `FurtherProofs.InstantonKnot.index_greenSum`: the index of an operator beside an invertible one.
* `FurtherProofs.InstantonKnot.ArePairSigns.mul_apply_eq_mul_apply_swap`: **the order of two
  ends** with degrees.
-/

open MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R : PathOperator H} {R' : PathOperator H'} {σ : ℝ}

/-- Operators beside each other have both limits. -/
theorem greenSum_mem_greenHull {β₀ β₁ : H →L[ℝ] H} {β₀' β₁' : H' →L[ℝ] H'} {S : PathOperator H}
    {T : PathOperator H'} (hS : S ∈ greenHull σ R β₀ β₁) (hT : T ∈ greenHull σ R' β₀' β₁') :
    greenSum S T ∈ greenHull σ (greenSum R R') (termSum β₀ β₀') (termSum β₁ β₁') := by
  have h1 := corner_greenTogether_mem (S := withoutBorder S) (T := withoutBorder T) hS hT
  rw [greenTogether_eq_withoutBorder] at h1
  exact h1

/-- **The index of an operator beside an invertible one.** -/
theorem index_greenSum {S : PathOperator H} (hS : S.IsInvertible) (T : PathOperator H') :
    (greenSum S T).toLinearMap.index = T.toLinearMap.index := by
  obtain ⟨e, rfl⟩ := hS
  let Φ := lpProd H H' (volume : Measure ℝ)
  have h1 (f) : greenSum (e : PathOperator H) T f = Φ.symm (e (Φ f).1, T (Φ f).2) := rfl
  let p : SquarePaths (WithLp 2 (H × H')) →ₗ[ℝ] SquarePaths H' := .snd ℝ _ _ ∘ₗ Φ.toLinearMap
  have hp : Function.Surjective p := fun y => ⟨Φ.symm (0, y), by simp [p]⟩
  let K : (greenSum (e : PathOperator H) T).ker →ₗ[ℝ] T.ker :=
    p.restrict fun f hf => by
      have h2 : Φ.symm (e (Φ f).1, T (Φ f).2) = 0 := hf
      exact congrArg Prod.snd (Φ.symm.map_eq_zero_iff.1 h2)
  have hK : Function.Bijective K := by
    have h2 (f : (greenSum (e : PathOperator H) T).ker) : (Φ f).1 = 0 := by
      have h2 : Φ.symm (e (Φ f).1, T (Φ f).2) = 0 := f.2
      exact e.map_eq_zero_iff.1 (congrArg Prod.fst (Φ.symm.map_eq_zero_iff.1 h2))
    refine ⟨fun f g h => Subtype.ext (Φ.injective
      (Prod.ext ((h2 f).trans (h2 g).symm) (congrArg Subtype.val h))), fun y => ?_⟩
    have h3 : T y = 0 := y.2
    exact ⟨⟨Φ.symm (0, y), by simp [h1, h3]⟩,
      Subtype.ext (congrArg Prod.snd (Φ.apply_symm_apply (0, y.1)))⟩
  have hC : (T.range.mkQ ∘ₗ p).ker = (greenSum (e : PathOperator H) T).range := by
    ext f
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    refine ⟨fun ⟨y, hy⟩ => ⟨Φ.symm (e.symm (Φ f).1, y), ?_⟩, ?_⟩
    · have h2 : T y = (Φ f).2 := hy
      exact (h1 _).trans (by simp [h2])
    · rintro ⟨g, rfl⟩
      exact ⟨(Φ g).2, by simp [p, h1]⟩
  let C := (Submodule.quotEquivOfEq _ _ hC.symm).trans
    ((T.range.mkQ ∘ₗ p).quotKerEquivOfSurjective (T.range.mkQ_surjective.comp hp))
  rw [LinearMap.index_eq_finrank_sub, LinearMap.index_eq_finrank_sub,
    (LinearEquiv.ofBijective K hK).finrank_eq, C.finrank_eq]

variable {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)} [CompleteSpace H] {hσ : σ * σ = 1}

/-- **The order of two ends**, if the operators between them have the difference of the degrees `i`
and `j` as their index. -/
theorem ArePairSigns.mul_apply_eq_mul_apply_swap {J C : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    {τ : 𝓛 × 𝓛 → 𝓛 × 𝓛 →
      BorderFunction (SquarePaths (WithLp 2 (H × H))) (SquarePaths (WithLp 2 (H × H)))}
    {E : LimitPath β → LimitPath β → ℤ} (h : ArePairSigns hσ R R J C β β τ₀ τ₀ τ E)
    (hJ : (swapCopies H H).arrowCongr (swapCopies H H) J = -J)
    (hC : (swapCopies H H).arrowCongr (swapCopies H H) C = -C) {p q : LimitPath β}
    (hp : ArePartnerPaths R R J C p.1.2 p.1.2) (hq : ArePartnerPaths R R J C p.1.2 q.1.2)
    {T : PathOperator H} (hT : T ∈ greenHull σ R (β q.1.1) (β p.1.1)) {i j : ℤ}
    (hi : T.toLinearMap.index = j - i) :
    ((j / 2).negOnePow : ℤ) * E p q = (i / 2).negOnePow * E q p := by
  have h1 := (hq.swap h.isComplexFor h.isComplexFor hJ hC).hasParity hp h.isComplexFor hσ
    h.isGreenLine_left.isGreen h.isGreenLine_left.isGreen
  rw [p.2, q.2] at h1
  have hc := h.isGreenLine_left.isSignedLine.isOperatorClass q.1.1 p.1.1
  obtain ⟨k, l, S, hS, iS⟩ := hc.exists_isInvertible
  have h2 := (hc.isFredholm_index hS iS hT).2.symm.trans hi
  have h3 := ZMod.natCast_eq_zero_iff_even.1 (h1 hS iS)
  obtain ⟨m, hm⟩ : Even (j - i) := by
    rw [← h2, Int.even_sub, Int.even_coe_nat, Int.even_coe_nat]
    exact (Nat.even_add.1 h3).symm
  rw [← two_mul] at hm
  rw [h.apply_eq_mul_apply_swap hJ hC hp hq hT (hi.trans hm), ← mul_assoc,
    show j / 2 = i / 2 + m by omega, Int.negOnePow_add]
  have h4 := congrArg Units.val (Int.units_mul_self m.negOnePow)
  push_cast at h4 ⊢
  linear_combination (i / 2).negOnePow * E q p * h4

end FurtherProofs.InstantonKnot
