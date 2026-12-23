/-
The canonical sign-ordering of a framed Heegaard diagram which presents its framing.
-/
import Canon.Lemmas.Hennings.SignOrder.Proofs.LooseCode
import Canon.Lemmas.Hennings.SignOrder.Moves
import Canon.Lemmas.Kuperberg.FramedCrossingSign

/-!
# The sign of a framed Heegaard diagram

The circles of a framed Heegaard diagram may have corners at their base points. When the diagram
presents its framing, the canonical sign-ordering of the circles is the sign of their classes.

## Main results

* `AdditionalLemmas.SignOrder.isSignOrdered_iff_pairSign_eq_one`: the canonical sign-ordering.
-/

open Kuperberg Manifold3 FurtherProofs.KuperbergFramed AdditionalLemmas.Hennings
open scoped Manifold ContDiff

namespace AdditionalLemmas.SignOrder

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g c : ℕ}
  {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M} {θl θu : Fin g → ℝ}
  {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ} {lower upper : Fin g → ℝ × List (Fin c)} {n t : Fin c → ℤ}

/-- **The canonical sign-ordering of a framed Heegaard diagram** which presents its framing is the
sign of the classes of its circles. -/
theorem isSignOrdered_iff_pairSign_eq_one
    (hc : IsFramedHeegaardCode o F {p | h p ≤ 0} {p | 0 ≤ h p} α β lower upper n t)
    (hp : IsLooselyPresented o F h α β χ)
    (hC : IsCombed o F {p | h p ≤ 0} {p | 0 ≤ h p} α β h θl ϑl ψl θu ϑu ψu)
    (hr : IsReading α β ϑl ψl ϑu ψu (fun i => (lower i).2) (fun j => (upper j).2) n t) :
    IsSignOrdered o {p | h p ≤ 0} {p | 0 ≤ h p} α β ↔
      pairSign o {p | h p ≤ 0} {p | 0 ≤ h p} α β = 1 :=
  (isSignOrdered_iff_isPositivePair (isHeegaardCode_of_isFramedHeegaardCode hc)
    (hasSmoothCode_of_isReading hp hC hr)).trans pairSign_eq_one_iff.symm

end AdditionalLemmas.SignOrder
