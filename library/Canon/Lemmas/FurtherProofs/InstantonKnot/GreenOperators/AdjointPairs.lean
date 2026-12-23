/-
Signs of pairs of limits beside adjoint operators, for other Green operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.RebasedSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TwistedPairs

/-!
# Pairs of limits beside adjoint operators

An operator stands beside the adjoint of another one, in two copies.  The inverse of the static part
of the other operator is replaced by the inverse of another static operator.  Then the limits are
moved by a constant term, and the signs of pairs of limits can be chosen as the old ones.

## Main result

* `FurtherProofs.InstantonKnot.ArePairSigns.exists_of_isOtherGreen_adjoint`: **the signs of pairs
  of limits** beside adjoint operators, for other Green operators.
-/

open ContinuousLinearMap (adjoint)

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem termSum_adjoint_sub {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] (b : H →L[ℝ] H)
    (a c : H' →L[ℝ] H') :
    termSum b (adjoint (a - c)) = termSum b (adjoint a) - termSum (0 : H →L[ℝ] H) (adjoint c) := by
  rw [map_sub]
  exact ContinuousLinearMap.ext fun v => WithLp.ofLp_injective 2
    (Prod.ext (sub_zero (b v.fst)).symm rfl)

variable {H₁ H₂ H₃ H₄ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [NormedAddCommGroup H₃]
  [InnerProductSpace ℝ H₃] [CompleteSpace H₃] [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄]
  [CompleteSpace H₄] {𝓛 𝓜 : Type*} {σ : ℝ} {hσ : σ * σ = 1} {R₁ : PathOperator H₁}
  {R₂ S₂ : PathOperator H₂} {R₃ : PathOperator H₃} {R₄ S₄ : PathOperator H₄} {c : H₂ →L[ℝ] H₂}
  {c' : H₄ →L[ℝ] H₄} {b : 𝓛 → H₁ →L[ℝ] H₁} {a a₁ : 𝓛 → H₂ →L[ℝ] H₂} {b' : 𝓜 → H₃ →L[ℝ] H₃}
  {a' a₁' : 𝓜 → H₄ →L[ℝ] H₄}

/-- **The signs of pairs of limits beside adjoint operators**, for other Green operators. Partners
stay partners, and their signs do not change. -/
theorem ArePairSigns.exists_of_isOtherGreen_adjoint {J C} {τ₀ τ' τ E υ₀ υ'}
    (hE : ArePairSigns hσ (greenSum R₁ (adjoint R₂)) (greenSum R₃ (adjoint R₄)) J C
      (fun l : 𝓛 => termSum (b l) (adjoint (a l))) (fun l : 𝓜 => termSum (b' l) (adjoint (a' l)))
      τ₀ τ' τ E) (h₂ : IsOtherGreen c R₂ S₂) (h₄ : IsOtherGreen c' R₄ S₄)
    (ha : ∀ l, a₁ l = a l - c) (ha' : ∀ l, a₁' l = a' l - c')
    (h₁ : IsGreenLine hσ (greenSum R₁ (adjoint S₂))
      (fun l : 𝓛 => termSum (b l) (adjoint (a₁ l))) υ₀)
    (h₁' : IsGreenLine hσ (greenSum R₃ (adjoint S₄))
      (fun l : 𝓜 => termSum (b' l) (adjoint (a₁' l))) υ')
    (h2 : ∀ s t, HasParity (greenHull σ (greenSum R₁ (adjoint R₂)) (termSum (b s) (adjoint (a s)))
        (termSum (b t) (adjoint (a t)))) 0 →
      AreOtherSigns (termSum (0 : H₁ →L[ℝ] H₁) (adjoint c)) (greenSum R₁ (adjoint R₂))
        (greenHull σ (greenSum R₁ (adjoint R₂)) (termSum (b s) (adjoint (a s)))
          (termSum (b t) (adjoint (a t)))) (τ₀ s t) (υ₀ s t))
    (h2' : ∀ s t, HasParity (greenHull σ (greenSum R₃ (adjoint R₄))
        (termSum (b' s) (adjoint (a' s))) (termSum (b' t) (adjoint (a' t)))) 0 →
      AreOtherSigns (termSum (0 : H₃ →L[ℝ] H₃) (adjoint c')) (greenSum R₃ (adjoint R₄))
        (greenHull σ (greenSum R₃ (adjoint R₄)) (termSum (b' s) (adjoint (a' s)))
          (termSum (b' t) (adjoint (a' t)))) (τ' s t) (υ' s t)) :
    ∃ C₁ υ E₁, ArePairSigns hσ (greenSum R₁ (adjoint S₂)) (greenSum R₃ (adjoint S₄)) J C₁
      (fun l : 𝓛 => termSum (b l) (adjoint (a₁ l))) (fun l : 𝓜 => termSum (b' l) (adjoint (a₁' l)))
        υ₀ υ' υ E₁ ∧
      ∀ {l m p q} {x y} {x₁ y₁}, x.1 = (l, p) → y.1 = (m, q) →
        ArePartnerPaths (greenSum R₁ (adjoint R₂)) (greenSum R₃ (adjoint R₄)) J C x.1.2 y.1.2 →
        (∀ z, p z = x₁ z + termSum (0 : H₁ →L[ℝ] H₁) (adjoint c)) →
        (∀ z, q z = y₁ z + termSum (0 : H₃ →L[ℝ] H₃) (adjoint c')) →
          ∃ p₁ q₁, p₁.1 = (l, x₁) ∧ q₁.1 = (m, y₁) ∧ ArePartnerPaths (greenSum R₁ (adjoint S₂))
            (greenSum R₃ (adjoint S₄)) J C₁ p₁.1.2 q₁.1.2 ∧ E₁ p₁ q₁ = E x y := by
  have h5 := (IsOtherGreen.refl (R := R₁)).sum h₂.adjoint
  have h5' := (IsOtherGreen.refl (R := R₃)).sum h₄.adjoint
  have h6 (l) : termSum (b l) (adjoint (a₁ l)) =
      termSum (b l) (adjoint (a l)) - termSum (0 : H₁ →L[ℝ] H₁) (adjoint c) := by
    rw [ha, termSum_adjoint_sub]
  have h6' (l) : termSum (b' l) (adjoint (a₁' l)) =
      termSum (b' l) (adjoint (a' l)) - termSum (0 : H₃ →L[ℝ] H₃) (adjoint c') := by
    rw [ha', termSum_adjoint_sub]
  obtain ⟨υ, E₁, h3, h4⟩ := hE.exists_of_isOtherGreen h5 h5' h6 h6' h₁ h₁' h2 h2'
  refine ⟨_, υ, E₁, h3, fun {l m p q x y x₁ y₁} hx hy h hp hq => ?_⟩
  obtain ⟨⟨l, p⟩, h7⟩ := x
  obtain ⟨⟨m, q⟩, h7'⟩ := y
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hy
  obtain rfl : x₁ = fun z => p z - termSum (0 : H₁ →L[ℝ] H₁) (adjoint c) :=
    funext fun z => eq_sub_of_add_eq (hp z).symm
  obtain rfl : y₁ = fun z => q z - termSum (0 : H₃ →L[ℝ] H₃) (adjoint c') :=
    funext fun z => eq_sub_of_add_eq (hq z).symm
  exact ⟨⟨_, (congrArg (· - _) h7).trans (h6 l).symm⟩,
    ⟨_, (congrArg (· - _) h7').trans (h6' m).symm⟩, rfl, rfl,
    h.of_isOtherGreen hE.isComplexFor h5 h5', h4 rfl rfl h⟩

end FurtherProofs.InstantonKnot
