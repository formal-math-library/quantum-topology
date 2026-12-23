/-
Turns of the limits of pairs of operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.EndSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedPairs

/-!
# Turns of pairs of limits

A turn of the limits in one copy which commutes with the complex structure, and which keeps the
coherent signs, changes the signs of all pairs of limits by the same sign.

## Main results

* `FurtherProofs.InstantonKnot.ArePairSigns.exists_forall_eq_mul`: **one sign for all turned
  limits.**
* `FurtherProofs.InstantonKnot.MovedEnd.termSum_comp_path`: turned ends of coupled operators.
-/

open ContinuousLinearMap (adjoint)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The identity keeps all signs. -/
private theorem keepsGreenSigns_id {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (σ : ℝ) (R : PathOperator K) (β₀ β₁ : K →L[ℝ] K)
    (τ : BorderFunction (SquarePaths K) (SquarePaths K)) :
    KeepsGreenSigns σ R (.id ℝ K) 0 β₀ β₁ τ τ := fun {p q S S'} _ _ h => by
  have h1 := (isTurn_id R).comp_eq_turnedOperator_comp S
  rw [turnedOperator_id, h] at h1
  refine congrArg (fun S => τ S) (ContinuousLinearMap.ext fun x => ?_)
  obtain ⟨f, hf⟩ := (isTurn_id R).isInvertible_turnUnknowns.surjective x.1
  exact (Prod.ext hf rfl : (_, x.2) = x) ▸ DFunLike.congr_fun h1 (f, x.2)

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {𝓛 𝓜 : Type*} {σ : ℝ}
  {hσ : σ * σ = 1} {R : PathOperator H} {R' : PathOperator H'}
  {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : 𝓛 × 𝓜 → 𝓛 × 𝓜 → BorderFunction (SquarePaths (WithLp 2 (H × H')))
    (SquarePaths (WithLp 2 (H × H')))} {E : LimitPath β → LimitPath β' → ℤ}

/-- **One sign for all turned limits.** -/
theorem ArePairSigns.exists_forall_eq_mul (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
    (hR : Function.Injective (greenSum R R')) (hRd : DenseRange (greenSum R R')) {g c : H →L[ℝ] H}
    (hg : IsTurn R (.const ℝ g) (.const ℝ c))
    (hgJ : J ∘L termSum g (.id ℝ H') = termSum g (.id ℝ H') ∘L J) {ι : Type*}
    {x x' : ι → LimitPath β} {i : ι → LimitPath β'}
    (hx : ∀ a, ArePartnerPaths R R' J C (x a).1.2 (i a).1.2)
    (hp : ∀ a z, g ∘L (x a).1.2 z = c + (x' a).1.2 z ∘L g)
    (hτ : ∀ a b, KeepsGreenSigns σ R g c (β (x a).1.1) (β (x b).1.1) (τ₀ (x a).1.1 (x b).1.1)
      (τ₀ (x' a).1.1 (x' b).1.1)) :
    ∃ χ : ℤ, χ * χ = 1 ∧ ∀ a, E (x' a) (i a) = χ * E (x a) (i a) := by
  refine hg.exists_forall_eq_mul_of_partner (σ := σ) (p := fun p : LimitPath β => p.1.2)
    (q := fun q : LimitPath β' => q.1.2) hR hRd h.isComplexFor hgJ hx hp
    (τ := fun s t => τ (s.1.1.1, s.2.1.1) (t.1.1.1, t.2.1.1)) ?_ h.mul_self h.isPathRatio
  intro a b m n T T' hT hi hTT'
  have h1 (a : ι) : g ∘L β (x a).1.1 = c + β (x' a).1.1 ∘L g := by
    have h1 := hp a 0
    rwa [(x a).2, (x' a).2] at h1
  have h2 (a : ι) : .id ℝ H' ∘L β' (i a).1.1 = 0 + β' (i a).1.1 ∘L .id ℝ H' := (zero_add _).symm
  have h3 : HasParity (greenHull σ R' (β' (i a).1.1) (β' (i a).1.1)) 0 := by
    obtain ⟨-, d, -, hd, -⟩ := h.areSumsOfSigns
    have h3 := hd ((x a).1.1, (i a).1.1) ((x a).1.1, (i a).1.1)
    rwa [CharTwo.add_self_eq_zero] at h3
  simp only [(x _).2, (i _).2] at hT
  exact h.areSumsOfSigns.eq_of_turned h.isGreenLine (h.isGreenLine_left.comp Prod.fst)
    (h.isGreenLine_right.comp Prod.snd) hg (isTurn_id R') (x := ((x a).1.1, (i a).1.1))
    (y := ((x b).1.1, (i b).1.1)) (x' := ((x' a).1.1, (i a).1.1)) (y' := ((x' b).1.1, (i b).1.1))
    (h1 a) (h1 b) (h2 a) (h2 b) h3 (hτ a b) (keepsGreenSigns_id _ _ _ _ _) hT hi hTT'

section Ends

universe u

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {s t : MovedEnd H₁ H₂}
  {g c : H₁ →L[ℝ] H₁}

/-- **Turned ends of coupled operators.** -/
theorem MovedEnd.termSum_comp_path (hg : g ∘L adjoint g = .id ℝ H₁)
    (h₁ : g ∘L s.β₁ = c + t.β₁ ∘L g) (h₂ : ∀ z, s.terms z = t.terms z) (hn : s.n = t.n ∘L g)
    (hn' : s.n' = t.n' ∘L g) (κ : ℝ) (z : unitInterval) :
    termSum g (.id ℝ H₂) ∘L s.path κ z =
      termSum c 0 + t.path κ z ∘L termSum g (.id ℝ H₂) := by
  have h3 {β β' : H₂ →L[ℝ] H₂} (h : β = β') :
      .id ℝ H₂ ∘L adjoint β = 0 + adjoint β' ∘L .id ℝ H₂ := h ▸ (zero_add _).symm
  have h4 : s.β₂ = t.β₂ := by rw [← s.terms.target, h₂, t.terms.target]
  rw [path, path, Path.trans_apply, Path.trans_apply]
  split
  · exact termSum_comp_termSum h₁ (h3 (h₂ _))
  · refine CoupledEnd.termSum_comp_path h₁ (h3 h4) hn ?_ κ _
    rw [hn', ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.comp_assoc, hg]
    rfl

end Ends

end FurtherProofs.InstantonKnot
