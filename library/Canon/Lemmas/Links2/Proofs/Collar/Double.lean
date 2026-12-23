/-
The double of a handlebody: the version of the proofs.
-/
import Canon.Lemmas.Links2.Proofs.Collar.Regluing
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Doubling
import Canon.Published2.Collar.Double

/-!
# The double of a handlebody

The lower part of a Morse flow with one source and one sink is a handlebody, given without its
boundary surface.  The proofs form its double; it is the official double of a compact oriented
manifold.

## Main results

* `Published2.Links.Collar.exists_diffeomorph_double`
-/

open Manifold (Orientation)
open scoped Manifold ContDiff

namespace Published2.Links.Collar

variable {M : Canon.ClosedOrientedManifold 3} {H : Canon.HeegaardFlow M} (m : H.MiddleSurface)

/-- **The double.**  The double of the lower part is its official double, up to an
orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_double :
    ∃ Φ : (Published2.Collar.double (isBoundaryCollar_collarLow m)).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        m.double.carrier,
      (Published2.Collar.double (isBoundaryCollar_collarLow m)).orientation.Preserves
        (Orientation.ofOther m.double.orientation) Φ := by
  obtain ⟨jA, jB, hj⟩ := m.isGluedAlong_double
  have h := (isGlueData_iff m.isCollar_collarLow m.isCollar_collarLow).1 hj
  rw [Orientation.ofOther_neg] at h
  obtain ⟨hB, -⟩ := exists_diffeomorph_regluing m (φ := Diffeomorph.refl (𝓡 2) m.surface.carrier ∞)
    fun x => Canon.isOrientationPreserving_id _ x
  obtain ⟨i, j, hij⟩ := (Published2.Collar.exists_isOrientedGluing (isBoundaryCollar_collarLow m) hB
    (Orientation.reverses_neg_iff.2 (Orientation.preserves_diffeomorph_refl _))).choose_spec
  obtain ⟨Φ, hΦ, -⟩ := hij.exists_diffeomorph
    ⟨h.toIsGluing.symm, h.preserves_right, h.preserves_left⟩
  exact ⟨Φ, hΦ⟩

end Published2.Links.Collar
