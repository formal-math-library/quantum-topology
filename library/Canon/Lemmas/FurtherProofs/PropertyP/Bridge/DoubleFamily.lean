/-
Flat connections on the double of the filled ring.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.DoublePhase
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.FlatFamily

/-!
# Flat connections on the double of the filled ring

On the union of two halves which are mirror images, both filled with the folded surfaces, there are
infinitely many classes of flat connections.

## Main results

* `FurtherProofs.PropertyP.IsFoldPhase.exists_flatFamily`
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The elements of the group which commute with the rotation, up to the sign. -/
theorem pairTwist_mul_rotation (m : ℕ) (g : Fin 2 → ℤˣ) :
    (g 0 * g 1 ^ m = 1 → pairTwist g * pairTwist ![(-1) ^ m, -1] =
      pairTwist ![(-1) ^ m, -1] * pairTwist g) ∧
    (g 0 * g 1 ^ m = -1 → pairTwist g * pairTwist ![(-1) ^ m, -1] =
      -(pairTwist ![(-1) ^ m, -1] * pairTwist g)) := by
  have h : unitJ * (unitI * unitJ) = unitI := by
    rw [← mul_assoc, unitJ_mul_unitI, neg_mul, mul_assoc, unitJ_mul_self, mul_neg_one, neg_neg]
  rcases m.even_or_odd with hm | hm <;> rcases Int.units_eq_one_or (g 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (g 1) with h1 | h1 <;>
      simp [pairTwist, hm, h0, h1, unitJ_mul_unitI, unitJ_mul_self, mul_assoc, h]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f f' : Fin 3 → (y : N) → TangentSpace J y}
  {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {m : ℕ}
  {W : Piece (Fin 2 → ℤˣ) pairTwist} {s : smoothRing.piece m → ℍ[ℝ]} {w : W → ℍ[ℝ]} {O : Set W}
  {μ : W → smoothRing.piece m} {t : W → ℝ} {Φ : TorusEnd W.frame (Fin 2 → ℤˣ)}
  {K : Set (smoothRing.piece m)} {v : W → ℂ} {L L' : TwistedHalf f A c} {R R' : TwistedHalf f' A' c}
  {σ : L.toPiece → smoothRing.piece m} {τ : R.toPiece → smoothRing.piece m} {σ' : L'.toPiece → W}
  {τ' : R'.toPiece → W}

/-- **The double of the filled ring** has infinitely many classes of flat connections. -/
theorem IsFoldPhase.exists_flatFamily (hv : IsFoldPhase O μ t K v)
    (hL : TwistedHalf.IsFilling s w O μ t Φ σ σ') (hR : TwistedHalf.IsFilling s w O μ t Φ τ τ')
    (hn : ∀ r y, 0 < r → σ (L.neck (r, y)) = ringMirror m (τ (R.neck (r, y))))
    (hτ : ∀ x, ringHeight (smoothRing.base m (τ x)) ≤ 4) (hK : K ⊆ τ '' {x | R.neckTime x ≤ 0})
    {X : TwistedSpace} {i : OpenPartialHomeomorph L'.toPiece X}
    {k : OpenPartialHomeomorph R'.toPiece X} {T : ℝ} (hX : L'.IsUnion R' X i k T) :
    ∃ B : Ioo (0 : ℝ) 1 → Fin 4 → X → ℍ[ℝ], (∀ s, IsFlatConnection X (B s)) ∧
      ∀ s t, IsGaugeEquivalent X.frame pairTwist (B s) (B t) → s = t := by
  obtain ⟨u, hu, hu1, hug, ⟨r, hr⟩, S, c, b, hS, hSg, hS1, hc, hc0, hc1, hb, hb0, hb1, huc⟩ :=
    hv.exists_union hL hR hn hτ hK hX
  obtain ⟨B, hB, hB'⟩ := FurtherProofs.PropertyP.exists_flatFamily (γ := ![(-1) ^ m, -1])
    (γ' := ![-1, 1]) (by
      rw [(pairTwist_mul_rotation m _).2 (by simp)]) hu hu1 (fun g x => (hug g x).imp
        (fun h => ⟨h.2, (pairTwist_mul_rotation m g).1 h.1⟩)
        fun h => ⟨h.2, (pairTwist_mul_rotation m g).2 h.1⟩) hr hS hSg hS1 hc hc0 hc1 hb hb0 hb1 huc
  exact ⟨fun s => B s, fun s => hB s, fun s t h => Subtype.ext (hB' s s.2 t t.2 h)⟩

end FurtherProofs.PropertyP
