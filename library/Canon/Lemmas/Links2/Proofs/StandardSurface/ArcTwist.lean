/-
The twists across the holes of the standard surface are powers of Dehn twists.
-/
import Canon.Lemmas.Links2.Proofs.DehnTwist.Power
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcTwist

/-!
# The twists across the holes of the standard surface

`Canon.StandardSurface.arcTwist` is a diffeomorphism of the standard surface of genus `g`, the twist
by `n` turns along a band across one of the holes.  Its mapping class is the `n`-th power of the
Dehn twist about the core of the band.

## Main results

* `Published2.Links.ArcTwist.exists_zpow_arcTwist`
-/

open Set
open scoped Manifold

namespace Published2.Links.ArcTwist

open Canon.StandardSurface (arcBand arcTwist isAnnularBand_arcBand)
open Published2.Links.DehnTwist (middleBand)

/-- **The twists across a hole are the powers of a Dehn twist.**  For each orientation `o` of the
standard surface and each set `P` of marked points off the band, the class of the twist by `n` turns
is the `n`-th power of one Dehn twist about the core of the band, the right-handed one if the band
preserves `o` and the left-handed one if it reverses `o`. -/
theorem exists_zpow_arcTwist {g k : ℕ} (hk : k < g) (s : Bool)
    (o : Manifold.Orientation (𝓡 2) (Canon.HandlebodyProfile.Surface g))
    {P : Set (Canon.HandlebodyProfile.Surface g)} (hP : Disjoint (range (arcBand g k s)) P) :
    ∃ φ : Surface.Mod o P,
      ((Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o
            (middleBand (isAnnularBand_arcBand hk s)) ∧
          Surface.IsDehnTwist o P (Canon.Band.core (arcBand g k s)) φ ∨
        (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves (-o)
            (middleBand (isAnnularBand_arcBand hk s)) ∧
          Surface.IsPositiveDehnTwist o P (Canon.Band.core (arcBand g k s)) φ) ∧
      ∀ n : ℤ, ∃ F : Surface.diffeoGroup o P,
        (∀ x, (F : Canon.HandlebodyProfile.Surface g ≃ₜ Canon.HandlebodyProfile.Surface g) x =
          arcTwist g s hk n x) ∧ (QuotientGroup.mk F : Surface.Mod o P) = φ ^ n := by
  obtain ⟨φ, hφ, h⟩ :=
    DehnTwistPower.exists_zpow_of_isAnnularBand o (isAnnularBand_arcBand hk s) hP
  refine ⟨φ, hφ, fun n => ?_⟩
  obtain ⟨F, hF, hn⟩ := h n
  exact ⟨F, congrFun hF, hn⟩

end Published2.Links.ArcTwist
