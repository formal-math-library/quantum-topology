/-
The sign of a line of coupled operators, from the signs of its ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LineEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairSigns

/-!
# Signs of lines and of their ends

Coupled operators over a line become complex linear beside a partner, and so do their ends.  The
ratio of coherent signs and complex ones is the product of the signs of both ends.

## Main results

* `FurtherProofs.InstantonKnot.MovedEnd.isInvertible_path`: the limits of a partner.
* `FurtherProofs.InstantonKnot.IsCoupledLine.isRatioBeside`: **the sign of a line.**
-/

open MeasureTheory Set
open ContinuousLinearMap (adjoint)
open scoped BoundedContinuousFunction

noncomputable section

namespace FurtherProofs.InstantonKnot

universe u

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {R₁ : PathOperator H₁}
  {R₂ : PathOperator H₂} {σ κ : ℝ}

/-- **Static operators stay invertible** while their terms move and the coupling is switched on. -/
theorem MovedEnd.isInvertible_path {s : MovedEnd H₁ H₂} (hκ : 0 < κ)
    (h : ∀ z ∈ Ioc 0 κ, IsBelow (coupledOperator R₁ R₂ (s.n.compLpL 2 volume)
      (s.n'.compLpL 2 volume) (.const ℝ s.β₁) (.const ℝ s.β₂) z))
    (h₁ : (greenOperator R₁ (.const ℝ s.β₁)).IsInvertible)
    (h₂ : ∀ z, (greenOperator R₂ (.const ℝ (s.terms z))).IsInvertible) (z : unitInterval) :
    (greenOperator (greenSum R₁ (adjoint R₂)) (.const ℝ (s.path κ z))).IsInvertible := by
  have h3 (w : unitInterval) : (greenOperator (greenSum R₁ (adjoint R₂))
      (.const ℝ (termSum s.β₁ (adjoint (s.terms w))))).IsInvertible := by
    have h3 := isInvertible_greenOperator_adjoint (h₂ w)
    rw [adjointTerm_const] at h3
    exact isInvertible_greenOperator_termSum h₁ h3
  obtain ⟨w, hw⟩ | ⟨w, hw⟩ := (Path.trans_range s.uncoupled (s.coupled κ)).subset ⟨z, rfl⟩
  · exact hw ▸ h3 w
  have h4 := h3 1
  rw [Path.target] at h4
  refine hw ▸ isInvertible_of_isBelow (T := fun w => greenOperator (greenSum R₁ (adjoint R₂))
    (.const ℝ (s.coupled κ w))) (continuous_greenOperator_const continuous_const
      (s.coupled κ).continuous) (fun w => ?_) (z₀ := 0) (by rwa [Path.source]) w
  rcases eq_or_ne w 0 with rfl | h0
  · rw [Path.source]
    first
      | exact isBelow_of_isInvertible h4
      | have h5 {K : SquarePaths (WithLp 2 (H₁ × H₂)) →L[ℝ] SquarePaths (WithLp 2 (H₁ × H₂))}
            (hK : K.IsInvertible) : IsBelow K := by
          obtain ⟨e, rfl⟩ := hK
          refine ⟨(‖e.symm.toContinuousLinearMap‖ + 1)⁻¹, by positivity, fun x => ?_⟩
          rw [inv_mul_le_iff₀ (by positivity)]
          have h := e.symm.toContinuousLinearMap.le_of_opNorm_le (lt_add_one _).le (e x)
          rwa [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h
        exact h5 h4
  · change IsBelow (greenOperator _ (.const ℝ (s.toCoupledEnd.path κ w)))
    rw [CoupledEnd.path, greenOperator_coupling]
    exact h _ ⟨mul_pos (unitInterval.pos_iff_ne_zero.2 h0) hκ, mul_le_of_le_one_left hκ.le w.2.2⟩

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  {R' : PathOperator H'} {hσ : σ * σ = 1}
  {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
  {s t : MovedEnd H₁ H₂} {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁} {b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂}
  {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂} {m : ℕ} {a : Fin m → SquarePaths H₂} {𝓛 𝓜 : Type*}
  {β : 𝓛 → WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂)} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (WithLp 2 (H₁ × H₂)))
    (SquarePaths (WithLp 2 (H₁ × H₂)))}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}

/-- **The sign of a line of coupled operators** is the product of the signs of its ends beside the
partner `q`. -/
theorem IsCoupledLine.isRatioBeside {q : LimitPath β'}
    (h : IsCoupledLine σ R₁ R₂ R' J C κ s.toCoupledEnd t.toCoupledEnd (q.1.2 1) b₁ b₂ N N' a) {τ E}
    (hE : ArePairSigns hσ (greenSum R₁ (adjoint R₂)) R' J C β β' τ₀ τ' τ E) (hκ : 0 < κ)
    (h₁ : IsGreen R₁) (h₂ : IsGreen R₂)
    (hs₁ : (greenOperator R₁ (.const ℝ s.β₁)).IsInvertible)
    (ht₁ : (greenOperator R₁ (.const ℝ t.β₁)).IsInvertible)
    (hs₂ : ∀ z, (greenOperator R₂ (.const ℝ (s.terms z))).IsInvertible)
    (ht₂ : ∀ z, (greenOperator R₂ (.const ℝ (t.terms z))).IsInvertible) (hq : Continuous q.1.2)
    (hqi : ∀ z, (greenOperator R' (.const ℝ (q.1.2 z))).IsInvertible) {p p' : LimitPath β}
    (hp : p.1.2 = s.path κ) (hp' : p'.1.2 = t.path κ) :
    ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C p.1.2 q.1.2 ∧
    ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C p'.1.2 q.1.2 ∧
    IsRatioBeside σ (greenSum R₁ (adjoint R₂)) R' J C (s.path κ) (t.path κ) (q.1.2 1)
      (τ₀ p.1.1 p'.1.1) (E p q * E p' q) := by
  obtain ⟨h3, h4⟩ := h.isLinearEnd hσ h₁ h₂ hE.isGreenLine_right.isGreen hE.isComplexFor
  have h5 := hp ▸ h3.arePartnerPaths_moved hκ hs₁ hs₂ hq hqi
  have h6 := hp' ▸ h4.arePartnerPaths_moved hκ ht₁ ht₂ hq hqi
  exact ⟨h5, h6, hp ▸ hp' ▸ hE.isRatioBeside h5 h6⟩

end FurtherProofs.InstantonKnot
