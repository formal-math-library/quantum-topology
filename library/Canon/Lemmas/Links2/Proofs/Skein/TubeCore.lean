/-
The core of a thin tube threaded by a polynomial.
-/
import Canon.Lemmas.Links2.Proofs.Skein.CoreSkein
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.ThinTube

/-!
# The core of a thin tube threaded by a polynomial

A polynomial in one variable gives a skein of the solid torus: the powers of the variable are the
parallel copies of the core.  The official identification of the skein module with the polynomials
is the inverse map.

## Main results

* `Published2.Links.Skein.coreSkein_eq_symm`: the skein of a polynomial is the official one.
-/

open Polynomial

noncomputable section

namespace Published2.Links.Skein

open _root_.Skein GluingEpimorphism

/-- The skein of the core threaded by the complex polynomial `P` is the skein that the official
identification with the polynomials takes to `P`, for every width `ε` of the core. -/
theorem coreSkein_eq_symm {A : ℂˣ} {ε : ℝ} (hε : 0 < ε) (P : ℂ[X]) :
    Canon.TubeExterior.coreSkein (a := A) P =
      ((solidTorusSkeinEquiv ℂ A).trans (solidTorusPolynomialEquiv ℂ A hε)).symm P := by
  rw [Canon.TubeExterior.coreSkein, Canon.SolidTorus.threadEach_coreLink]
  exact LinearMap.congr_fun (coreSkeinOf_eq_symm ℂ A hε) P

end Published2.Links.Skein

end
