/-
Signs of operators beside adjoint ones, for other Green operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.AdjointSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.RebasedPairs

/-!
# Signs beside adjoint operators and other Green operators

The inverse of one static operator is replaced by that of another one.  Then the same holds for the
adjoint operators and for those which are read backwards.  The signs of operators beside adjoint
ones are carried over if the index is even.

## Main results

* `FurtherProofs.InstantonKnot.IsOtherGreen.adjoint`: **adjoint operators.**
* `FurtherProofs.InstantonKnot.IsOtherGreen.opposite`: operators which are read backwards.
* `FurtherProofs.InstantonKnot.IsOtherGreen.areOtherSigns`: coherent signs are carried over if
  they agree for one operator.
* `FurtherProofs.InstantonKnot.AreAdjointSums.areOtherSigns`: **signs beside adjoint operators.**
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis (fibreMul)
open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction RealInnerProductSpace
open private carriedClass_eq greenTogether_comp_prodMap
  FurtherProofs.InstantonKnot.IsOtherGreen.exists_operator from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.RebasedPairs
open private corner_carried_mem from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R R₁ : PathOperator H} {b : H →L[ℝ] H} {σ : ℝ}

private theorem greenOperator_const_zero : greenOperator R (.const ℝ 0) = .id ℝ _ :=
  ContinuousLinearMap.ext fun f => by
    rw [greenOperator, show BoundedContinuousFunction.const ℝ (0 : H →L[ℝ] H) = 0 from rfl]
    simp

variable (R) in
/-- The same Green operator. -/
theorem IsOtherGreen.refl : IsOtherGreen 0 R R where
  isInvertible := by
    rw [greenOperator_const_zero]
    exact isInvertible_id _
  comp_eq := by rw [greenOperator_const_zero, ContinuousLinearMap.comp_id]

/-- **Adjoint operators.** -/
theorem IsOtherGreen.adjoint [CompleteSpace H] (h : IsOtherGreen b R R₁) :
    IsOtherGreen (adjoint b) (adjoint R) (adjoint R₁) where
  isInvertible := by
    have h1 := isInvertible_greenOperator_adjoint h.isInvertible
    rwa [adjointTerm_const] at h1
  comp_eq := by
    obtain ⟨G, hG, rfl⟩ := h.exists_equiv
    obtain ⟨B, hB⟩ : ∃ B : PathOperator H, B = fibreMul volume 2 (.const ℝ b) := ⟨_, rfl⟩
    have h1 : greenOperator (adjoint R) (.const ℝ (adjoint b)) =
        .id ℝ _ + adjoint B ∘L adjoint R := by
      rw [hB, adjoint_fibreMul, adjointTerm_const]
      rfl
    have h2 (f : SquarePaths H) : G f = f + B (R f) := by
      rw [hB]
      exact DFunLike.congr_fun hG f
    refine ContinuousLinearMap.ext fun f => ext_inner_right ℝ fun g => ?_
    obtain ⟨g, rfl⟩ := G.surjective g
    rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left]
    change ⟪f + adjoint B (adjoint R f), R (G.symm (G g))⟫ = _
    rw [G.symm_apply_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, h2, map_add, inner_add_right]

section Opposite

variable {β₀ β₁ : H →L[ℝ] H} {σ' : ℝ} {τ τ₁ : BorderFunction (SquarePaths H) (SquarePaths H)}

private theorem greenOperator_neg_const : greenOperator (oppositeOperator R) (.const ℝ (-b)) =
    backwardOperator (greenOperator R (.const ℝ b)) :=
  greenOperator_oppositeOperator fun _ => rfl

/-- **Opposite operators.** -/
theorem IsOtherGreen.opposite (h : IsOtherGreen b R R₁) :
    IsOtherGreen (-b) (oppositeOperator R) (oppositeOperator R₁) where
  isInvertible := by
    rw [greenOperator_neg_const]
    exact .comp ⟨backwardPath.toContinuousLinearEquiv, rfl⟩
      (h.isInvertible.comp ⟨backwardPath.toContinuousLinearEquiv, rfl⟩)
  comp_eq := by
    rw [greenOperator_neg_const]
    refine ContinuousLinearMap.ext fun f => ?_
    have h1 (R : PathOperator H) (f : SquarePaths H) :
        oppositeOperator R f = -backwardPath (R (backwardPath f)) := rfl
    have h2 : backwardOperator (greenOperator R (.const ℝ b)) f =
      backwardPath (greenOperator R (.const ℝ b) (backwardPath f)) := rfl
    rw [ContinuousLinearMap.comp_apply, h1, h1, h2, backwardPath_backwardPath]
    exact congrArg (fun g => -backwardPath g) (DFunLike.congr_fun h.comp_eq (backwardPath f))

/-- **Signs which are read backwards.** -/
theorem AreOtherSigns.opposite (h : AreOtherSigns b R (greenHull σ R β₀ β₁) τ τ₁) (hσ : σ' = -σ) :
    AreOtherSigns (-b) (oppositeOperator R) (greenHull σ' (oppositeOperator R) (-β₀) (-β₁))
      (τ.carried backwardPath.toContinuousLinearEquiv backwardPath.toContinuousLinearEquiv)
      (τ₁.carried backwardPath.toContinuousLinearEquiv
        backwardPath.toContinuousLinearEquiv) := fun {m n S} hS hSi => by
  have h1 : carried backwardPath.toContinuousLinearEquiv.symm
      backwardPath.toContinuousLinearEquiv.symm (S ∘L
        (greenOperator (oppositeOperator R) (.const ℝ (-b))).prodMap (.id ℝ (Fin m → ℝ))) =
      carried backwardPath.toContinuousLinearEquiv.symm backwardPath.toContinuousLinearEquiv.symm S
        ∘L (greenOperator R (.const ℝ b)).prodMap (.id ℝ (Fin m → ℝ)) := by
    have h0 (f : SquarePaths H) : greenOperator (oppositeOperator R) (.const ℝ (-b))
        (backwardPath f) = backwardPath (greenOperator R (.const ℝ b) f) := by
      rw [greenOperator_neg_const]
      exact congrArg (fun g => backwardPath (greenOperator R (.const ℝ b) g))
        (backwardPath_backwardPath f)
    exact ContinuousLinearMap.ext fun u => congrArg (fun g =>
      (backwardPath.toContinuousLinearEquiv.symm.toContinuousLinearMap.prodMap (.id ℝ (Fin n → ℝ)))
        (S (g, u.2))) (h0 u.1)
  have h2 := corner_carried_mem hσ hS
  rw [h1] at h2
  refine (h h2 (isInvertible_carried hSi)).trans ?_
  rw [← h1]
  rfl

end Opposite

variable [CompleteSpace H] {N β₀ β₁ : H →L[ℝ] H}
  {ω : BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **Distinguished signs** over the other Green operator. -/
private theorem IsSkewSign.comp_symm {G : SquarePaths H ≃L[ℝ] SquarePaths H}
    (hG : G.toContinuousLinearMap = greenOperator R (.const ℝ b)) (h : IsSkewSign σ R N β₀ β₁ ω)
    (hb : ∀ x, ⟪b x, N x⟫ = 0) : IsSkewSign σ (R ∘L G.symm.toContinuousLinearMap) N (β₀ - b)
      (β₁ - b) (ω.carried G (.refl ℝ _)) := by
  obtain ⟨D, ς, hς, h1, h2⟩ := h
  have h3 := hς.carried (a := G) (b := .refl ℝ (SquarePaths H))
  simp only [carriedClass_eq hG, ← sub_add_eq_add_sub] at h3
  refine ⟨_, _, h3, fun p q S hS i => ?_, fun c h₀ h₁ hc => ?_⟩
  · rw [← carriedClass_eq hG] at hS
    exact h1 _ (corner_carried_symm_mem hS) (isInvertible_carried i)
  · obtain ⟨c', hc'⟩ : ∃ c', c' = c + BoundedContinuousFunction.const ℝ b := ⟨_, rfl⟩
    have h4 := greenOperator_comp_symm hG c'
    rw [hc', add_sub_cancel_right, ← hc'] at h4
    have h5 (f : SquarePaths H) : greenOperator (R ∘L G.symm.toContinuousLinearMap) c (G f) =
        greenOperator R c' f :=
      (DFunLike.congr_fun h4 (G f)).symm.trans (congrArg (greenOperator R c')
        (G.symm_apply_apply f))
    have h6 : carried G.symm (.refl ℝ (SquarePaths H)) (withoutBorder (greenOperator
        (R ∘L G.symm.toContinuousLinearMap) c)) = withoutBorder (greenOperator R c') :=
      ContinuousLinearMap.ext fun x => Prod.ext (h5 x.1) rfl
    refine (congrArg (fun S => ς 1 S) h6).trans (h2 c' ?_ ?_ fun t x => ?_)
    · have h7 := h₀.add_const b
      rw [sub_add_eq_add_sub, sub_add_cancel] at h7
      rw [hc']
      exact h7
    · have h7 := h₁.add_const b
      rw [sub_add_eq_add_sub, sub_add_cancel] at h7
      rw [hc']
      exact h7
    · have h7 : c' t x = c t x + b x := by
        rw [hc']
        rfl
      rw [h7, inner_add_left, hc, hb, add_zero]

section Lines

variable {𝓛 : Type*} {hσ : σ * σ = 1} {β : 𝓛 → H →L[ℝ] H}
  {τ υ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **Coherent signs are carried over** if they agree for one operator. -/
theorem IsOtherGreen.areOtherSigns (h : IsOtherGreen b R R₁) (hτ : IsGreenLine hσ R β τ)
    (hυ : IsGreenLine hσ R₁ (fun s => β s - b) υ) {s t : 𝓛} {m n : ℕ}
    {S : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    (hS : corner S ∈ greenHull σ R₁ (β s - b) (β t - b)) (hSi : S.IsInvertible)
    (hSυ : υ s t S = τ s t (S ∘L (greenOperator R (.const ℝ b)).prodMap (.id ℝ _))) :
    AreOtherSigns b R (greenHull σ R (β s) (β t)) (τ s t) (υ s t) := by
  obtain ⟨G, hG, rfl⟩ := h.exists_equiv
  have h1 := hτ.comp_symm hG
  obtain ⟨c, -, hc⟩ := (h1.isSignedLine.orients s t).exists_isMultiple
    (hυ.isSignedLine.orients s t) (h1.isSignedLine.isOperatorClass s t)
  have h2 {m n : ℕ} (S : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)) :
      (τ s t).carried G (.refl ℝ _) S =
        τ s t (S ∘L (greenOperator R (.const ℝ b)).prodMap (.id ℝ _)) := by
    rw [← hG]
    rfl
  have h3 := hc _ hS hSi
  have h4 := (h1.isSignedLine.orients s t).mul_self hS hSi
  rw [h2, hSυ] at h3
  rw [h2] at h4
  have h5 : c = 1 := by
    linear_combination (1 - c) * h4 -
      τ s t (S ∘L (greenOperator R (.const ℝ b)).prodMap (.id ℝ _)) * h3
  intro m n S hS hSi
  rw [← h2]
  refine (hc S ?_ hSi).trans (by rw [h5, one_mul])
  rw [← carriedClass_eq hG]
  rw [← hG] at hS
  exact hS

end Lines

section Sums

variable [CompleteSpace H'] {𝓛 : Type*} {hσ : σ * σ = 1} {R' : PathOperator H'}
  {β₁ : 𝓛 → H' →L[ℝ] H'} {β₂ : 𝓛 → H →L[ℝ] H}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {σ₂ υ₂ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ υ : 𝓛 → 𝓛 →
    BorderFunction (SquarePaths (WithLp 2 (H' × H))) (SquarePaths (WithLp 2 (H' × H)))}

/-- **The signs of operators beside adjoint ones** over the other Green operator. -/
theorem AreAdjointSums.areOtherSigns (h : AreAdjointSums hσ R' R β₁ β₂ σ₁ σ₂ τ)
    (h' : AreAdjointSums hσ R' R₁ β₁ (fun s => β₂ s - b) σ₁ υ₂ υ) (hR : IsOtherGreen b R R₁)
    {s t : 𝓛} (hs : AreOtherSigns b R (greenHull σ R (β₂ s) (β₂ t)) (σ₂ s t) (υ₂ s t))
    (he : HasParity (greenHull σ (greenSum R' (adjoint R)) (termSum (β₁ s) (adjoint (β₂ s)))
      (termSum (β₁ t) (adjoint (β₂ t)))) 0) :
    AreOtherSigns (termSum 0 (adjoint b)) (greenSum R' (adjoint R))
      (greenHull σ (greenSum R' (adjoint R)) (termSum (β₁ s) (adjoint (β₂ s)))
        (termSum (β₁ t) (adjoint (β₂ t)))) (τ s t) (υ s t) := by
  have hA := (IsOtherGreen.refl R').sum hR.adjoint
  have hl (s) : termSum (β₁ s) (adjoint (β₂ s - b)) =
      termSum (β₁ s) (adjoint (β₂ s)) - termSum 0 (adjoint b) := by
    rw [map_sub]
    exact congrArg (termSum · _) (sub_zero _).symm
  -- both signs for one operator
  obtain ⟨d, υ', hυ', -⟩ := h.exists_areAdjointSigns
  obtain ⟨ω, hω, -⟩ := hυ'.exists_isSkewSign s t
  obtain ⟨p₁, q₁, S₁, m₁, i₁⟩ :=
    (h.isGreenLine_left.isSignedLine.isOperatorClass s t).exists_isInvertible
  obtain ⟨p₂, q₂, S₂, m₂, i₂⟩ :=
    (h.isGreenLine_right.isSignedLine.isOperatorClass s t).exists_isInvertible
  obtain ⟨p, q, X, m, i⟩ := (hυ'.isGreenLine.isSignedLine.isOperatorClass s t).exists_isInvertible
  obtain ⟨S₂', rfl, m₂', i₂'⟩ := hR.exists_operator m₂ i₂
  obtain ⟨X', rfl, m', i'⟩ := hR.adjoint.exists_operator m i
  have e1 := h.isAdjointSum he hω m₁ i₁ m₂ i₂ m i
  obtain ⟨Γ, hΓ, hΓ'⟩ := (hR.sum hR.adjoint).exists_equiv
  have hω' := hω.comp_symm hΓ (inner_termSum_adjoint b)
  have hl₂ (s) : termSum (β₂ s - b) (adjoint (β₂ s - b)) =
      termSum (β₂ s) (adjoint (β₂ s)) - termSum b (adjoint b) := by
    rw [map_sub]
    rfl
  rw [← hΓ', ← hl₂, ← hl₂] at hω'
  have he' : HasParity (greenHull σ (greenSum R' (adjoint R₁)) (termSum (β₁ s) (adjoint (β₂ s - b)))
      (termSum (β₁ t) (adjoint (β₂ t - b)))) 0 := fun k n S hS hSi => by
    obtain ⟨Δ, hΔ, hΔ'⟩ := hA.exists_equiv
    rw [hl, hl, hΔ', ← carriedClass_eq hΔ] at hS
    exact he (corner_carried_symm_mem hS) (isInvertible_carried hSi)
  have hA' (s) : adjoint (β₂ s) - adjoint b = adjoint (β₂ s - b) := (map_sub _ _ _).symm
  rw [hA', hA'] at m'
  have e2 := h'.isAdjointSum he' hω' m₁ i₁ m₂' i₂' m' i'
  have e3 : ω.carried Γ (.refl ℝ _) (greenTogether S₂' X') = ω (greenTogether S₂' X' ∘L
      (greenOperator (greenSum R (adjoint R)) (.const ℝ (termSum b (adjoint b)))).prodMap
        (.id ℝ _)) := by
    rw [← hΓ]
    rfl
  rw [e3, greenTogether_comp_prodMap, hs m₂ i₂'] at e2
  have h1 : S₁ ∘L (greenOperator R' (.const ℝ 0)).prodMap (.id ℝ _) = S₁ := by
    rw [greenOperator_const_zero]
    rfl
  have h2 := corner_greenTogether_mem m₁ m'
  have h3 := h'.isGreenLine
  rw [hl, hl] at h2
  simp only [hl] at h3
  have h4 : υ s t (greenTogether S₁ X') = τ s t (greenTogether S₁ X' ∘L
      (greenOperator (greenSum R' (adjoint R)) (.const ℝ (termSum 0 (adjoint b)))).prodMap
        (.id ℝ _)) := by
    rw [greenTogether_comp_prodMap, h1, e1, e2]
  intro k n S hS hSi
  exact hA.areOtherSigns h.isGreenLine h3 h2
    (isInvertible_carried (isInvertible_together i₁ i')) h4 hS hSi

end Sums

end FurtherProofs.InstantonKnot
