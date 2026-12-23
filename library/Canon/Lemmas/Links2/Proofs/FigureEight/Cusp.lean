import Canon.Lemmas.Links2.Proofs.Hyperbolic.FrameTranslation
import Canon.Lemmas.Links2.Proofs.Hyperbolic.RileyGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.CuspLink
import Canon.Published2.RileyGroup.Cusp

/-!
# The cusp of the figure-eight knot

In the proofs the longitude of the figure-eight knot is the Eisenstein integer `2 + 4 ω`, and the
translations by meridians and longitudes are elements of Riley's group.  The number is the official
longitude, and the translations are the official peripheral isometries, for `σ = ω`.

* `toComplex_longitude`: the longitudes agree.
* `isometryGroupEquiv_peripheral`: the peripheral isometries agree.
-/

open Canon.EisensteinInt (toComplex toComplex_apply omegaComplex)
open Canon.UpperHalfSpace3 (frameTranslation toIsometryEquiv_apply)
open Canon.UpperHalfSpace3.FigureEight (toGroup cuspShift toGroup_cuspShift_smul)

namespace Published2.Links.RileyGroup

/-- **The longitudes agree**: the Eisenstein integer `2 + 4 ω` of the proofs is, as a complex
number, the official longitude of the figure-eight knot for the cube root of unity `ω`. -/
theorem toComplex_longitude : toComplex Canon.UpperHalfSpace3.FigureEight.longitude =
    RileyGroup.longitude omegaComplex := by
  simp [Canon.UpperHalfSpace3.FigureEight.longitude, RileyGroup.longitude, toComplex_apply]

/-- **The peripheral isometries agree**: the translation by `n` meridians and `j` longitudes in the
group of the proofs is, in the coordinates of the other upper half-space, the official isometry of
the curve `n m + j l` on the peripheral torus, for the cube root of unity `ω` and all integers `n`
and `j`. -/
theorem isometryGroupEquiv_peripheral (n j : ℤ) :
    Hyperbolic.isometryGroupEquiv (RileyGroup.peripheral omegaComplex (.ofAdd (n, j))) =
      (toGroup (cuspShift n j)).1 := by
  refine (Parabolic.isometryGroupEquiv_cuspTranslation 1
    (n + j * RileyGroup.longitude omegaComplex)).trans (IsometryEquiv.ext fun p => ?_)
  refine Eq.trans ?_ (toGroup_cuspShift_smul n j p).symm
  rw [frameTranslation, one_mul, inv_one, mul_one, toIsometryEquiv_apply, toComplex_longitude,
    mul_one]

end Published2.Links.RileyGroup
