import Canon.Lemmas.Links3.Algebra.WedgeTwoForms
import Canon.Lemmas.Manifold3.Brieskorn
import Canon.Published3.Complex.KahlerSquare

/-!
# The square of the Kähler form of the space of three complex dimensions

The form by which complex surfaces in `ℂ³` are oriented is half the square of the Kähler form.

## Main results

* `Published3.Links.KahlerSquare.kahlerSquare_eq`
-/

namespace Published3.Links.KahlerSquare

/-- **The square of the Kähler form of `ℂ³`** is twice the alternating form of the proofs, which is
the area form of the complex surfaces. -/
theorem kahlerSquare_eq :
    (kahlerSquare (EuclideanSpace ℂ (Fin 3))).toAlternatingMap = (2 : ℝ) • Manifold3.kahlerForm :=
  AlternatingMap.ext fun u => WedgeTwoForms.wedgeAt_self_apply (kahlerForm _) u

end Published3.Links.KahlerSquare
