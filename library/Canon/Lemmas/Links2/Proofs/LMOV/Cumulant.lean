import Canon.Lemmas.LMOV.Cumulant.Basic
import Canon.Published2.Cumulant

/-!
# Joint cumulants

The cumulants that the proofs about the integrality of link invariants use are the official joint
cumulants.

## Main results

* `Published2.Links.LMOV.cumulant_eq`: the two cumulants agree.
-/

namespace Published2.Links.LMOV

/-- **Cumulants.** The cumulant of a finite set in the sense of the proofs is the official joint
cumulant, for all moments with values in a commutative ring. -/
theorem cumulant_eq {ι K : Type*} [DecidableEq ι] [CommRing K] :
    _root_.LMOV.Cumulant.cumulant (ι := ι) (K := K) = Published2.Cumulant.jointCumulant :=
  rfl

end Published2.Links.LMOV
