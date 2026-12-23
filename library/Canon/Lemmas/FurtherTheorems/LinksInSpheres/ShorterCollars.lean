/-
Gluings of bordisms and shorter collars.
-/
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.SignatureCollarShrink

/-!
# Gluings and shorter collars

A gluing of bordisms only sees the collars near the ends, so they may be made shorter.

## Main results

* `FurtherTheorems.LinksInSpheres.isGluing_shrink_iff`: shorter collars of the glued ends.
* `FurtherTheorems.LinksInSpheres.isGluing_of_shrinkInCollar`,
  `FurtherTheorems.LinksInSpheres.isGluing_of_shrinkOutCollar`: shorter collars of the other ends.
-/

open scoped Manifold ContDiff
open Manifold BordismB

noncomputable section

namespace FurtherTheorems.LinksInSpheres

variable {m : ℕ} {L M N : ClosedOrientedManifold m} {W₁ : BordismB L M} {W₂ : BordismB M N}
  {W : BordismB L N} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}

/-- The collars of the glued ends may be made shorter. -/
theorem isGluing_shrink_iff {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    IsGluing (W₁.shrinkOutCollar hδ) (W₂.shrinkInCollar hδ') W j₁ j₂ ↔ IsGluing W₁ W₂ W j₁ j₂ :=
  ⟨fun h => h.of_equiv_source (W₁' := W₁) (W₂' := W₂) (Diffeomorph.refl (𝓡∂ (m + 1)) W₁.carrier ∞)
      (Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩
      ⟨δ / 4, by linarith, fun _ hp => shrunkCollar_of_lt hδ hp⟩
      (Diffeomorph.refl (𝓡∂ (m + 1)) W₂.carrier ∞) (Orientation.Preserves.id _)
      ⟨δ' / 4, by linarith, fun _ hp => shrunkCollar_of_lt hδ' hp⟩ ⟨1, one_pos, fun _ _ => rfl⟩,
    fun h => h.of_equiv_source (W₁' := W₁.shrinkOutCollar hδ) (W₂' := W₂.shrinkInCollar hδ')
      (Diffeomorph.refl (𝓡∂ (m + 1)) W₁.carrier ∞) (Orientation.Preserves.id _)
      ⟨1, one_pos, fun _ _ => rfl⟩
      ⟨δ / 4, by linarith, fun _ hp => (shrunkCollar_of_lt hδ hp).symm⟩
      (Diffeomorph.refl (𝓡∂ (m + 1)) W₂.carrier ∞) (Orientation.Preserves.id _)
      ⟨δ' / 4, by linarith, fun _ hp => (shrunkCollar_of_lt hδ' hp).symm⟩
      ⟨1, one_pos, fun _ _ => rfl⟩⟩

/-- A bordism that is glued from a piece and itself, with a shorter in-collar. -/
theorem isGluing_of_shrinkInCollar {C : BordismB M M} {V : BordismB M N} {δ : ℝ} (hδ : 0 < δ)
    {k₁ : C.carrier → V.carrier} {k₂ : V.carrier → V.carrier}
    (h : IsGluing C (V.shrinkInCollar hδ) (V.shrinkInCollar hδ) k₁ k₂) : IsGluing C V V k₁ k₂ :=
  have h' := h.of_equiv_source (W₁' := C) (W₂' := V) (Diffeomorph.refl (𝓡∂ (m + 1)) C.carrier ∞)
    (Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
    (Diffeomorph.refl (𝓡∂ (m + 1)) V.carrier ∞) (Orientation.Preserves.id _)
    ⟨δ / 4, by linarith, fun _ hp => shrunkCollar_of_lt hδ hp⟩ ⟨1, one_pos, fun _ _ => rfl⟩
  h'.of_equiv_target (X' := V) (Diffeomorph.refl (𝓡∂ (m + 1)) V.carrier ∞)
    (Orientation.Preserves.id _) ⟨δ / 4, by linarith, fun _ hp => shrunkCollar_of_lt hδ hp⟩
    ⟨1, one_pos, fun _ _ => rfl⟩

/-- A bordism that is glued from itself and a piece, with a shorter out-collar. -/
theorem isGluing_of_shrinkOutCollar {C : BordismB N N} {V : BordismB M N} {δ : ℝ} (hδ : 0 < δ)
    {k₁ : V.carrier → V.carrier} {k₂ : C.carrier → V.carrier}
    (h : IsGluing (V.shrinkOutCollar hδ) C (V.shrinkOutCollar hδ) k₁ k₂) : IsGluing V C V k₁ k₂ :=
  have h' := h.of_equiv_source (W₁' := V) (W₂' := C) (Diffeomorph.refl (𝓡∂ (m + 1)) V.carrier ∞)
    (Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩
    ⟨δ / 4, by linarith, fun _ hp => shrunkCollar_of_lt hδ hp⟩
    (Diffeomorph.refl (𝓡∂ (m + 1)) C.carrier ∞) (Orientation.Preserves.id _)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
  h'.of_equiv_target (X' := V) (Diffeomorph.refl (𝓡∂ (m + 1)) V.carrier ∞)
    (Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩
    ⟨δ / 4, by linarith, fun _ hp => shrunkCollar_of_lt hδ hp⟩

end FurtherTheorems.LinksInSpheres

end
