/-
Coherent signs of operators over a cylinder, changed by one sign for each limit.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SignedLines

/-!
# One sign for each limit

Coherent signs of the operators over a cylinder stay coherent if they are changed by one sign for
each limit.

## Main result

* `FurtherProofs.InstantonKnot.IsSignedLine.twist`
-/

open Filter
open private orients_twist multiplies_twist from
  Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.NormalSigns

namespace FurtherProofs.InstantonKnot

/-- Coherent signs may be changed by **one sign for each limit**. -/
theorem IsSignedLine.twist {ι 𝓛 : Type*} {l : Filter ι} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Y : ι → ι → Pieces E F (E × E) (F × F)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
    {σ : 𝓛 → 𝓛 → BorderFunction E F} (hσ : IsSignedLine l Y 𝒟 σ) {ρ : 𝓛 → ℤ}
    (hρ : ∀ s, ρ s * ρ s = 1) : IsSignedLine l Y 𝒟 (twistedSigns ρ σ) :=
  ⟨hσ.isGlueing, fun s t => orients_twist hρ (hσ.orients s t), fun r s t =>
    multiplies_twist hρ hσ.isGlueing (hσ.multiplies r s t)⟩

end FurtherProofs.InstantonKnot
