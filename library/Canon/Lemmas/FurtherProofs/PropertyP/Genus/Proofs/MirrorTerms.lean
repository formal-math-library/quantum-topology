/-
Gauge transformations up to sign between the critical points of two opposite terms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignField

/-!
# Symmetries between the critical points of two opposite terms

On the neck of genus two the critical points `s` and `s'` of two terms `T σ` and `T σ'` look the
same, up to a gauge transformation which is defined up to sign, if the signs `σ * s i` and
`σ' * s' i` agree for the two families of loops.

## Main result

* `FurtherProofs.PropertyP.IsFramedNeck.exists_isSignedField_point`
-/

open scoped ContDiff Manifold Quaternion
open Set Manifold
open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N} {e f : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {κ : ℤˣ → Fin 2 → ℝ → ℝ → ℝ}
  {hκ : ∀ σ, IsLoopProfile (κ σ)} {ht : IsTwist f.toFun pairTwist} {V : Set N}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
  {T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ)} {σ σ' : ℤˣ} {s s' : Fin 3 → ℤˣ}

/-- **Gauge transformations up to sign** carry one critical point of two opposite terms to another
one, and the derivative of the term along. -/
theorem IsFramedNeck.exists_isSignedField_point
    (hN : IsFramedNeck (𝓡 3) e.toFun pairTwist d d' up low)
    (hκ1 : ∀ k t r, κ (-1) k t r = -κ 1 k t r)
    (hT : ∀ σ, (T σ).term = (hN.term e.isFrame (hκ σ)).moved hN.isTwist ht)
    (hTs : ∀ σ s, ∃ g g', IsNeckFrame f.isFrame pairTwist d d' up low ((T σ).point s) s g g')
    (hTr : ∀ σ, (T σ).IsRegular ht V K₀) (h0 : σ * s 0 = σ' * s' 0) (h1 : σ * s 1 = σ' * s' 1) :
    ∃ w, IsSignedField (𝓡 3) pairTwist univ w ∧
      signedTransform f.toFun w ((T σ).point s) = (T σ').point s' ∧
      ∀ a, IsConnection (𝓡 3) pairTwist a → ∀ i y, (T σ').term.deriv ((T σ').point s')
        (fun i y => (w y)⁻¹ * a i y * w y) i y =
          (w y)⁻¹ * (T σ).term.deriv ((T σ).point s) a i y * w y := by
  obtain ⟨g, g', hs⟩ := hTs σ s
  obtain ⟨h, h', hs'⟩ := hTs σ' s'
  have hc : ∀ σ s, IsConnection (𝓡 3) pairTwist ((T σ).point s) := fun σ s =>
    ((hTr σ).isNeckSystem.isQuietSystem.isCritical s).1
  have h2 : ∀ σ k t r, κ σ k t r = ((σ : ℤ) : ℝ) * κ 1 k t r := fun σ k t r => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hκ1]
  have h3 : ∀ k, loopSign s k * ((σ : ℤ) : ℝ) = loopSign s' k * ((σ' : ℤ) : ℝ) := fun k => by
    have h3 : σ * s (![1, 0] k) = σ' * s' (![1, 0] k) := by
      fin_cases k
      exacts [h1, h0]
    have h4 := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) h3
    simpa [loopSign, mul_comm] using h4
  rw [hT, hT]
  exact hN.exists_isSignedField ht (hκ σ) (hκ σ') (hc _ _) (hc _ _) hs hs' fun k t r => by
    rw [h2, h2 σ', ← mul_assoc, ← mul_assoc, h3]

end FurtherProofs.PropertyP
