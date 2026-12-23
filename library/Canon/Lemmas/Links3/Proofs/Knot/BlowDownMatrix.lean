import Canon.Lemmas.Lescop.PotentialFamily
import Canon.Published3.Knot.BlowDownMatrix

/-!
# The linking matrix after a blow-down

## Main results

* `Published3.Links.BlowDownMatrix.blowDownMatrix_eq`: the linking matrix that the proof of the
  formula of Lescop uses, for an unknot with framing `±1`, is the official one.
-/

namespace Published3.Links.BlowDownMatrix

/-- **The linking matrix after a blow-down.** -/
theorem blowDownMatrix_eq {ι : Type*} (E : Matrix ι ι ℤ) (ε : ℤˣ) (l : ι → ℤ) :
    Lescop.blowDownMatrix E l ε = Published3.blowDownMatrix E ε l :=
  rfl

end Published3.Links.BlowDownMatrix
