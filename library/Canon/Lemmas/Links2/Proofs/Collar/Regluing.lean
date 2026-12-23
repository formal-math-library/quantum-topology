/-
A handlebody glued to its reversed copy by a diffeomorphism of its boundary.
-/
import Canon.Bridge.Proofs.Manifold.MappingTorus
import Canon.Lemmas.Links2.Proofs.Collar.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Regluing

/-!
# A handlebody glued to its reversed copy

The lower part of a Morse flow with one source and one sink is a handlebody, given without its
boundary surface.  The proofs glue it to its copy with the reversed orientation by an
orientation-preserving diffeomorphism of the surface.  This is the official gluing of two compact
manifolds along their boundaries.

## Main results

* `Published2.Links.Collar.exists_diffeomorph_regluing`
-/

open Manifold (Orientation)
open scoped Manifold ContDiff

namespace Published2.Links.Collar

variable {M : Canon.ClosedOrientedManifold 3} {H : Canon.HeegaardFlow M} (m : H.MiddleSurface)

/-- The collar of the lower part is an official collar of its boundary, for the orientation of the
middle surface. -/
theorem isBoundaryCollar_collarLow :
    Published2.Collar.IsBoundaryCollar (Orientation.ofOther m.surface.orientation)
      (Orientation.ofOther (M.orientation.restrict H.lowPart)) m.collarLow := by
  refine ⟨Published2.Collar.isCollarOfEnd_iff.2 ⟨isEndCollar m.isCollar_collarLow, ?_⟩, ?_⟩
  · have h : (Skein.thickenedOrientation (Orientation.ofOther m.surface.orientation)).toOther =
        m.surface.orientation.prod Canon.ManifoldOrientation.real := by
      rw [Skein.thickenedOrientation, Orientation.toOther_prod, Orientation.toOther_ofOther]
      exact congrArg _ Orientation.toOther_realLine
    rw [← Orientation.preserves_toOther_iff, h]
    exact m.preservesOrientationAt_collarLow
  · have h : {p : m.surface.carrier × ℝ | 0 < p.2} = Set.univ ×ˢ Set.Ioi 0 := by
      ext p
      simp
    exact h ▸ m.isCompact_lowerPart_collarLow

/-- **The glued manifold.**  The lower part glued to itself by `φ` is the official manifold that is
glued from the lower part with the reversed orientation and the lower part, up to an
orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_regluing {φ : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier}
    (hφ : Canon.IsOrientationPreserving m.surface.orientation m.surface.orientation φ) :
    ∃ (hB : Published2.Collar.IsBoundaryCollar (-Orientation.ofOther m.surface.orientation)
        (-Orientation.ofOther (M.orientation.restrict H.lowPart)) m.collarLow)
      (hφ' : (-Orientation.ofOther m.surface.orientation).Reverses
        (Orientation.ofOther m.surface.orientation) φ)
      (Φ : (Published2.Collar.gluedManifold hB (isBoundaryCollar_collarLow m) φ hφ').carrier
        ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (m.regluing φ hφ).carrier),
      (Published2.Collar.gluedManifold hB (isBoundaryCollar_collarLow m) φ
        hφ').orientation.Preserves (Orientation.ofOther (m.regluing φ hφ).orientation) Φ := by
  have h := isBoundaryCollar_collarLow m
  have hB : Published2.Collar.IsBoundaryCollar (-Orientation.ofOther m.surface.orientation)
      (-Orientation.ofOther (M.orientation.restrict H.lowPart)) m.collarLow := by
    have h' := Published2.Collar.isCollarOfEnd_iff.1 h.1
    refine ⟨Published2.Collar.isCollarOfEnd_iff.2 ⟨h'.1, ?_⟩, h.2⟩
    rw [Skein.thickenedOrientation, Orientation.neg_prod]
    exact Orientation.preserves_neg_neg_iff.2 h'.2
  have hφ' : (-Orientation.ofOther m.surface.orientation).Reverses
      (Orientation.ofOther m.surface.orientation) φ :=
    Orientation.preserves_neg_neg_iff.2 ((Orientation.preserves_ofOther_iff _ _ _).2 hφ)
  obtain ⟨jA, jB, hj⟩ := m.isGluedAlong_regluing φ hφ
  obtain ⟨-, -, Φ, -, hΦ, -⟩ := exists_diffeomorph hB h hφ' hj
  exact ⟨hB, hφ', Φ, hΦ⟩

end Published2.Links.Collar
