/-
Numbers of unions of two halves with circles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.ProportionalHalves

/-!
# Numbers of halves with circles

The line acts on two connected halves, and the actions are the same on the neck.  Then the number of
solutions on the union is not zero if double-valued gauge transformations carry the connection zero
to all flat connections on it, and it is zero if there are infinitely many classes of these.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsCircleHalf.exists_hasNumber`
* `FurtherProofs.PropertyP.TwistedHalf.IsCircleHalf.hasNumber_zero`
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

namespace TwistedHalf.IsCircleHalf

variable [Nonempty N] {L : TwistedHalf f A c}
  {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c} [PreconnectedSpace L.toPiece]
  [PreconnectedSpace R.toPiece] {γ γ' : Fin 2 → ℤˣ} {Θ : ℝ → L.toPiece → L.toPiece}
  {ζ : L.toPiece → ℂ} {Θ' : ℝ → R.toPiece → R.toPiece} {ζ' : R.toPiece → ℂ} {ρ : ℝ → N → N}
  {η : N → ℂ} {ℓ : ℝ} (hL : L.IsCircleHalf γ Θ ζ ρ η ℓ) (hR : R.IsCircleHalf γ Θ' ζ' ρ η ℓ)
  (h0 : 0 < L.card ∨ 0 < R.card) (hγ : pairTwist γ' * pairTwist γ = -(pairTwist γ * pairTwist γ'))
include hL hR h0 hγ

/-- **The number of a union with circles** is not zero if the connection zero is related to all flat
connections. -/
theorem exists_hasNumber (H : ∀ X i k, L.IsUnion R X i k 1 → ∀ A, IsFlatConnection X A →
    ∃ w, IsDoubleGauge X.frame pairTwist w 0 A) : ∃ n ≠ 0, L.HasNumber R n := by
  obtain ⟨X, i, k, h, Θ'', ζ'', hX⟩ := hL.exists_isUnion hR le_rfl
  have hXc := h0.elim h.isConnected_of_card_pos h.symm.isConnected_of_card_pos
  exact ⟨number X [], hX.number_ne_zero hXc hγ (H X i k h), X, i, k, 1, h, hXc, rfl⟩

/-- **The number of a union with circles** is zero if there are infinitely many classes of flat
connections. -/
theorem hasNumber_zero {κ : Type*} [Infinite κ] (H : ∀ X i k, L.IsUnion R X i k 1 →
    ∃ B : κ → Fin 4 → X → ℍ[ℝ], (∀ s, IsFlatConnection X (B s)) ∧
      ∀ s t, IsGaugeEquivalent X.frame pairTwist (B s) (B t) → s = t) : L.HasNumber R 0 := by
  obtain ⟨X, i, k, h, Θ'', ζ'', hX⟩ := hL.exists_isUnion hR le_rfl
  have hXc := h0.elim h.isConnected_of_card_pos h.symm.isConnected_of_card_pos
  obtain ⟨B, hB, hB'⟩ := H X i k h
  exact ⟨X, i, k, 1, h, hXc, congrArg _ (hX.number_eq_zero hXc hγ hB hB')⟩

end TwistedHalf.IsCircleHalf

end FurtherProofs.PropertyP
