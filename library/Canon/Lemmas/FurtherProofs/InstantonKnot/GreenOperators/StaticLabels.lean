/-
Pairs of limits with other labels.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticPairs

/-!
# Pairs of limits with other labels

A limit of an operator may have several labels. If the static operator has the sign one between
them, then coherent signs do not see which of them is taken.

## Main result

* `FurtherProofs.InstantonKnot.ArePairSigns.eq_of_snd_eq`
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {σ : ℝ} {hσ : σ * σ = 1}
  {R : PathOperator H} {R' : PathOperator H'} {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
  {𝓛 𝓜 : Type*} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (H × H')))
    (SquarePaths (WithLp 2 (H × H')))} {E : LimitPath β → LimitPath β' → ℤ}

/-- **Pairs of limits with other labels** have the same sign. -/
theorem ArePairSigns.eq_of_snd_eq (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E) {p p' : LimitPath β}
    {q q' : LimitPath β'} (hp : p'.1.2 = p.1.2) (hq : q'.1.2 = q.1.2)
    (hpq : ArePartnerPaths R R' J C p.1.2 q.1.2)
    (h₀ : IsStaticSign σ R (fun _ => β p.1.1) (τ₀ p.1.1 p'.1.1))
    (h' : IsStaticSign σ R' (fun _ => β' q.1.1) (τ' q.1.1 q'.1.1)) : E p q = E p' q' := by
  have e₀ : β p.1.1 = β p'.1.1 := by rw [← p.2, ← p'.2, hp]
  have e' : β' q.1.1 = β' q'.1.1 := by rw [← q.2, ← q'.2, hq]
  have h1 := h.areSumsOfSigns.isStaticSign h.isGreenLine h.isGreenLine_left.isGreen
    h.isGreenLine_right.isGreen (s := (p.1.1, q.1.1)) (t := (p'.1.1, q'.1.1))
    (γ₁ := ⟨⟨fun _ => β p.1.1, continuous_const⟩, rfl, e₀⟩)
    (γ₂ := ⟨⟨fun _ => β' q.1.1, continuous_const⟩, rfl, e'⟩)
    (fun _ => h.isGreenLine_left.isInvertible _) (fun _ => h.isGreenLine_right.isInvertible _) h₀ h'
  have h2 := h.isPathRatio hpq (p' := p') (q' := q') (by rwa [hp, hq])
  rw [hp, hq] at h2
  have h3 := IsPathRatio.eq_one_of_arePartnerPaths (p := fun _ => p.1.2) hσ h.isGreenLine.isGreen
    h.isComplexFor (hpq.continuous_fst.comp continuous_snd) (fun _ => hpq)
    (by simp only [p.2, q.2]; exact h1) h2
  rw [← mul_one (E p q), ← h.mul_self p' q', ← mul_assoc, h3, one_mul]

end FurtherProofs.InstantonKnot
