/-
Twists along annular bands of the standard surfaces as Dehn twists.
-/
import Canon.Surface.Wajnryb.Proofs.Relations.BandTwists

/-!
# Twists along bands of the standard surfaces

The diffeomorphism `Canon.StandardSurface.bandTwist` turns a standard closed surface by `n` turns
along an annular band.  For a band that preserves the orientation, its mapping class is the `n`-th
power of the right-handed Dehn twist `Surface.IsDehnTwist` about the middle line of the band.

## Main results

* `Published2.Links.DehnTwist.isDehnTwist_iff_bandTwist`
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DehnTwist

open Canon Canon.StandardSurface HandlebodyProfile RegularFunction
open Canon.Skein.Torus (planeManifoldOrientation)

variable {g : ℕ} {e : ℝ × ℝ → Surface g}

/-- The mapping class of the twist along a band of the standard surface. -/
def bandTwistClass (he : IsAnnularBand (𝓡 2) e) (n : ℤ) :
    _root_.Surface.Mod (leftOrientation g) (∅ : Set (Surface g)) :=
  QuotientGroup.mk ⟨(StandardSurface.bandTwist he n).toHomeomorph,
    mem_diffeoGroup _ (isOrientationPreserving_bandTwist he n)⟩

/-- The classes of the twists along a band are the powers of the class of the twist by one turn. -/
theorem bandTwistClass_eq_zpow (he : IsAnnularBand (𝓡 2) e) (n : ℤ) :
    bandTwistClass he n = bandTwistClass he 1 ^ n :=
  (MonoidHom.mk' (fun m : Multiplicative ℤ => bandTwistClass he m.toAdd) fun m k =>
    congrArg (QuotientGroup.mk' _) (Subtype.ext (Homeomorph.ext fun x =>
      Band.twist_add he m.toAdd k.toAdd x))).apply_mint _ (Multiplicative.ofAdd n)

/-- **Twists along bands are Dehn twists.**  For an annular band of the standard surface that
preserves the orientation, a mapping class is the right-handed Dehn twist about the middle line of
the band exactly when its `n`-th power is, for every `n`, the class of the twist by `n` turns. -/
theorem isDehnTwist_iff_bandTwist (he : IsAnnularBand (𝓡 2) e)
    (hpos : IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g) e)
    (φ : _root_.Surface.Mod (leftOrientation g) (∅ : Set (Surface g))) :
    _root_.Surface.IsDehnTwist (leftOrientation g) ∅ (range fun x : ℝ => e (x, 0)) φ ↔
      ∀ n : ℤ, bandTwistClass he n = φ ^ n := by
  have key : ∀ φ, _root_.Surface.IsDehnTwist (leftOrientation g) ∅ (range fun x : ℝ => e (x, 0)) φ →
      bandTwistClass he 1 = φ := fun φ hφ => by
    obtain ⟨e', he', hpos', -, -, hcore, f, hf, rfl⟩ :=
      _root_.Surface.exists_band_of_isDehnTwist hφ isOpen_univ (subset_univ _)
    rw [toOther_leftOrientation] at hpos'
    have hcls : ∀ O : ManifoldOrientation (𝓡 2) (Surface g), O = StandardCollar.orientation g →
        Band.twistClass O he 1 = Band.twistClass O he' 1 := fun O hO => by
      subst hO
      exact _root_.Surface.DehnLickorish.twistClass_eq_of_range_core
        (S := StandardCollar.surface g) he he' hpos hpos' hcore.symm 1
    refine (_root_.Surface.modEquivOther (leftOrientation g)).injective ?_
    rw [bandTwistClass, _root_.Surface.modEquivOther_mk, _root_.Surface.modEquivOther_mk]
    exact (hcls _ (toOther_leftOrientation g)).trans
      (congrArg (MappingClassGroup.mk _ ∅) (Subtype.ext (Homeomorph.ext fun p => (hf p).symm)))
  refine ⟨fun hφ n => key φ hφ ▸ bandTwistClass_eq_zpow he n, fun h => ?_⟩
  obtain ⟨ψ, hψ⟩ := _root_.Surface.exists_isDehnTwist_of_band (leftOrientation g)
    (P := (∅ : Set (Surface g))) he (by rw [toOther_leftOrientation]; exact hpos) (disjoint_empty _)
  rwa [← zpow_one φ, ← h 1, key ψ hψ]

end Published2.Links.DehnTwist

end
