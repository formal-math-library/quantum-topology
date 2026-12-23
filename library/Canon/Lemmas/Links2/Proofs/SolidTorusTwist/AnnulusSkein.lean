import Canon.Homfly.FramedSkeinMap
import Canon.Lemmas.SkeinStructure.Meridian.TwistMap
import Canon.Published2.SolidTorusTwist

/-!
# The map of the skein of the solid torus induced by a twist

The thickened annulus `(S¹ × ℝ) × ℝ` is the open solid torus `S¹ × ℂ`.  The proofs use the map of
its framed HOMFLYPT skein that is induced by turning the discs `j` times.  This is the official map
of skeins for the official twist with the opposite number of turns.

## Main results

* `Published2.Links.AnnulusSkein.plane_twistMap`: the twists.
* `Published2.Links.AnnulusSkein.annulusTwist_eq_map`: the maps of skeins.
-/

open Homfly Skein SkeinStructure.Meridian
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.AnnulusSkein

/-- The thickened annulus as the open solid torus: the coordinate across the annulus and the height
are the real and the imaginary part. -/
def plane (x : (Circle × ℝ) × ℝ) : Circle × ℂ := (x.1.1, ⟨x.1.2, x.2⟩)

theorem plane_injective : Function.Injective plane := fun x y h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h3, h4⟩ := Complex.mk.inj h2
  exact Prod.ext (Prod.ext h1 h3) h4

/-- The twist with `j` turns of the proofs is the official one with `-j` turns. -/
theorem plane_twistMap (j : ℤ) (x : (Circle × ℝ) × ℝ) :
    plane (twistMap j x) = SolidTorusTwist.openTwist (-j) (plane x) :=
  Prod.ext rfl (Complex.ext rfl (add_comm _ _))

variable {R : Type*} [CommRing R] (a z δ : R)

/-- **The map of the skein of the solid torus induced by a twist** is the official map of framed
skeins, taken for the official twist read in the thickened annulus. -/
theorem annulusTwist_eq_map {j : ℤ} {τ : (Circle × ℝ) × ℝ → (Circle × ℝ) × ℝ}
    (h : ∀ x, plane (τ x) = SolidTorusTwist.openTwist (-j) (plane x))
    (hτ : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ τ)
    (hi : Function.Injective τ)
    (ho : (thickenedOrientation annulusOrientation).Preserves
      (thickenedOrientation annulusOrientation) τ) :
    annulusTwist a z δ j = FramedSkein.map a z δ hτ hi ho := by
  obtain rfl : τ = twistMap j :=
    funext fun x => plane_injective ((h x).trans (plane_twistMap j x).symm)
  rfl

end Published2.Links.AnnulusSkein
