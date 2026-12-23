/-
The signed multiplicities of the words of bordered codes, and glued codes.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.SignedCount
import Canon.Lemmas.FurtherProofs.GraphManifold.WordMultiplicity

/-!
# Signed multiplicities and glued codes

The words of the type D structure of a bordered code have signed multiplicities, at most their
ranks, that add their numbers of letters up to the determinants with the two loops.  So for a code
glued from two bordered codes they determine the determinant of the crossing matrix up to sign.

## Main definitions

* `FurtherProofs.GraphManifold.HasMultiplicities`: the signed multiplicities of the words.

## Main results

* `FurtherProofs.GraphManifold.exists_hasMultiplicities`: they exist.
* `FurtherProofs.GraphManifold.natAbs_det_glued`: the determinant of a glued code.
-/

noncomputable section

namespace FurtherProofs.GraphManifold

open HeegaardFloer BorderedFloer BorderedFloer.CodeGluing BorderedFloer.CurveUniqueness
  BorderedFloer.CurveClassification FloerAnalysis FloerAnalysis.BDC FloerTheory.BorderedUniqueness

/-- The words `w` with the multiplicities `m` have the signed numbers of letters that the bordered
code has for some directions of its curves. -/
def HasMultiplicities {m g : ℕ} (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1)) {r : ℕ} {k : Fin r → ℕ}
    (w : ∀ c, Fin (k c + 1) → ZMod 4) (a : Fin r → ℤ) : Prop :=
  ∃ (u : Fin m × ZMod 4 → ℤˣ) (δ : ℤˣ), IsEndOrientation edge u ∧ (∀ j, u (p₀, j) = pointSign j) ∧
    ∑ c, a c * letterSum (w c) 1 =
        δ * peripheralSign peripheralDirections 0 * loopDet p₀ low up u 0 ∧
      ∑ c, a c * letterSum (w c) 2 =
        δ * peripheralSign peripheralDirections 1 * loopDet p₀ low up u 1

/-- **The words of a bordered code have signed multiplicities**, at most their ranks. -/
theorem exists_hasMultiplicities {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
    (h : IsCircleCode p₀ edge low up P) {N : TypeD (BorderedGenerators p₀ low up)}
    (hi : ∀ x, N.idem x = generatorIdem low x.1) (hδ : N.δ = typeDMatrix p₀ edge low up P) {r : ℕ}
    {k rk : Fin r → ℕ} {w : ∀ c, Fin (k c + 1) → ZMod 4} (hs : IsSimpleFamily w)
    (hw : ∀ c, IsReducedWord (w c)) (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2))
    (hN : N.IsHomotopyEquivalent (wordTypeD w hw Φ)) :
    ∃ a : Fin r → ℤ, (∀ c, |a c| ≤ rk c) ∧ HasMultiplicities p₀ edge low up w a := by
  obtain ⟨u, hu, hp⟩ := exists_loopOrientation h.toIsLoopCode
  obtain ⟨σ, hσ, δ, hsum⟩ := exists_parity h hi hδ hu hp
  obtain ⟨a, ha, hd⟩ := exists_wordMultiplicity hσ hs hw Φ hN
  exact ⟨a, ha, u, δ, hu, hp, (hd 1).symm.trans (hsum 0), (hd 2).symm.trans (hsum 1)⟩

section glued

variable {m₁ m₂ n g₁ g₂ G : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)} {s : Fin n × ZMod 4 → ℤˣ} {r₁ r₂ : ℕ} {k₁ : Fin r₁ → ℕ}
  {k₂ : Fin r₂ → ℕ} {w₁ : ∀ c, Fin (k₁ c + 1) → ZMod 4} {w₂ : ∀ c, Fin (k₂ c + 1) → ZMod 4}
  {a₁ : Fin r₁ → ℤ} {a₂ : Fin r₂ → ℤ}

/-- **The determinant of a glued code** by the words of the pieces with their multiplicities. -/
theorem natAbs_det_glued
    (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)
    (hc : CodeDarts.IsDartCode edge circ) (h₁ : IsCircleCode p₁ edge₁ low₁ up₁ P₁)
    (h₂ : IsCircleCode p₂ edge₂ low₂ up₂ P₂) (hs : IsEndOrientation edge s)
    (ha₁ : HasMultiplicities p₁ edge₁ low₁ up₁ w₁ a₁)
    (ha₂ : HasMultiplicities p₂ edge₂ low₂ up₂ w₂ a₂) :
    (crossingMatrix circ (crossingSign s)).det.natAbs =
      (∑ c, ∑ d, a₁ c * a₂ d * (letterSum (w₁ c) 1 * letterSum (w₂ d) 1 -
        letterSum (w₁ c) 2 * letterSum (w₂ d) 2)).natAbs := by
  obtain ⟨u₁, δ₁, hu₁, hp₁, hv₁, hh₁⟩ := ha₁
  obtain ⟨u₂, δ₂, hu₂, hp₂, hv₂, hh₂⟩ := ha₂
  obtain ⟨δ, hδ⟩ := exists_det_eq_loopDet H hc h₁ h₂ hu₁ hu₂ hp₁ hp₂ hs
  have hsum : ∑ c, ∑ d, a₁ c * a₂ d * (letterSum (w₁ c) 1 * letterSum (w₂ d) 1 -
      letterSum (w₁ c) 2 * letterSum (w₂ d) 2) =
        (∑ c, a₁ c * letterSum (w₁ c) 1) * (∑ d, a₂ d * letterSum (w₂ d) 1) -
          (∑ c, a₁ c * letterSum (w₁ c) 2) * ∑ d, a₂ d * letterSum (w₂ d) 2 := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hsq : ∀ x : ℤˣ, (x : ℤ) * x = 1 := fun x => Int.units_coe_mul_self x
  have key : ∑ c, ∑ d, a₁ c * a₂ d * (letterSum (w₁ c) 1 * letterSum (w₂ d) 1 -
      letterSum (w₁ c) 2 * letterSum (w₂ d) 2) =
        ((δ₁ * δ₂ * δ : ℤˣ) : ℤ) * (crossingMatrix circ (crossingSign s)).det := by
    rw [hsum, hv₁, hh₁, hv₂, hh₂, hδ]
    push_cast
    linear_combination (δ₁ * δ₂ * (loopDet p₁ low₁ up₁ u₁ 0 * loopDet p₂ low₂ up₂ u₂ 0) : ℤ) *
      (hsq (peripheralSign peripheralDirections 0) - hsq δ) - (δ₁ * δ₂ *
        (loopDet p₁ low₁ up₁ u₁ 1 * loopDet p₂ low₂ up₂ u₂ 1) : ℤ) *
          (hsq (peripheralSign peripheralDirections 1) - hsq δ)
  rw [key, Int.natAbs_mul, Int.units_natAbs, one_mul]

end glued

end FurtherProofs.GraphManifold
