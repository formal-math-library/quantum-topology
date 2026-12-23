import Canon.Lemmas.Teichmuller.Penner.Horocycle
import Canon.Published2.Penner.Horocycle

/-!
# Heights of points over horocycles

## Main statements

* `Published2.Links.Teichmuller.horoHeight_eq`: the height of a point for the horocycle of a vector
  is the official pairing of the point with the light-like vector.
-/

open UpperHalfPlane

namespace Published2.Links.Teichmuller

/-- **Heights over horocycles.** The height of a point for the horocycle of a vector of the plane is
the official pairing of the point with the square of the vector. -/
theorem horoHeight_eq (z : ℍ) (u : ℝ × ℝ) :
    _root_.Teichmuller.horoHeight z u = Published2.Penner.conePairing ![u.1, u.2] z := by
  simp [_root_.Teichmuller.horoHeight, Published2.Penner.conePairing, Complex.normSq_apply]
  ring

end Published2.Links.Teichmuller
