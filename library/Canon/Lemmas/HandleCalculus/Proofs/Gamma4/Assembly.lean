/-
Orientation-preserving diffeomorphisms of space keeping the unit ball are trivial as markings.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Assembly.Connect
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Pairs
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Independence

/-!
# The criterion holds

Balls with valid levels have one value, and values correspond across the finitely many times of a
generic path without valid levels. So along a generic loop of balls the value comes back, and an
orientation-preserving diffeomorphism of space keeping the unit ball is equivalent to the identity
as a marking: this is Cerf's `Γ₄ = 0` in the form used for extending diffeomorphisms.

## Main results

* `HandleCalculus.Gamma4.markingEquiv_refl`
-/

noncomputable section

open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

/-- **`Γ₄ = 0`.** An orientation-preserving diffeomorphism of space which keeps the unit ball is
equivalent to the identity as a marking. -/
theorem markingEquiv_refl {k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hk : IsPositive k)
    (hb : k '' unitBall = unitBall) :
    MarkingEquiv k (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) :=
  markingEquiv_refl_of_valuation
    (fun _ _ hB hv => (exists_isValueOn hB hv).imp fun _ h => h.2)
    (fun _ _ _ _ _ hB hA hA' h h' => h.markingEquiv hB hA hA' h')
    (fun _ hΦ hpos => exists_markingEquiv_of_pairs hΦ hpos) k hk hb

end HandleCalculus.Gamma4

end
