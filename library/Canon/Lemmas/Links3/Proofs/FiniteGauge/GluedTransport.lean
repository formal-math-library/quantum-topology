import Canon.Lemmas.Bordism.GluingGauge
import Canon.Published3.FiniteGauge.GluedTransport

/-!
# The glued path transport of a gluing of bordisms

In a gluing of two bordisms the proofs use the path transport `BordismB.IsGluing.glue` that is glued
from two path transports on the pieces, which agree on the seam. It is the only one that is glued
from them in the official sense.

## Main result

* `Published3.Links.GluedTransport.isGluedTransport_iff_eq_glue`
-/

namespace Published3.Links.GluedTransport

open BordismB

/-- **Gluing.** If two path transports on the pieces of a gluing of bordisms agree on the seam, then
a path transport on the gluing is glued from them exactly when it is that of the proofs. -/
theorem isGluedTransport_iff_eq_glue {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} {G : Type*} [Group G] (h : IsGluing W₁ W₂ X j₁ j₂)
    {ρ₁ : PathTransport W₁.carrier G} {ρ₂ : PathTransport W₂.carrier G}
    (h₁₂ : ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd) {ρ : PathTransport X.carrier G} :
    IsGluedTransport h.left h.right ρ₁ ρ₂ ρ ↔ ρ = h.glue ρ₁ ρ₂ h₁₂ := by
  constructor
  · exact fun hρ => h.eq_glue (PathTransport.ext' fun γ => hρ.1 _ _ γ)
      (PathTransport.ext' fun γ => hρ.2 _ _ γ) h₁₂
  · rintro rfl
    exact ⟨fun _ _ γ => congrArg (fun σ : PathTransport W₁.carrier G => σ.toFun γ)
      (h.glue_comap_left ρ₁ ρ₂ h₁₂), fun _ _ γ => congrArg
        (fun σ : PathTransport W₂.carrier G => σ.toFun γ) (h.glue_comap_right ρ₁ ρ₂ h₁₂)⟩

end Published3.Links.GluedTransport
